import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Defs
import Mathlib.Logic.Function.Iterate

universe v

open GrinbergLiber

lemma hm {X : Type v} {l : List X} {x : X} (h : l.head? = some x) : x ∈ l := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
  simp

lemma dropThird {X : Type v} [DecidableEq X] {a b c : X} {ts : List X}
    {arc : X → X → Prop} {S : Finset X} (hc : c ∉ S) (hs : S.card = 2)
    (h : HasLinkage arc (a::b::c::ts) (insert c S)) :
    HasLinkage arc (a::b::c::ts) S := by
  obtain ⟨_,paths,nd,heads,ends⟩ := h
  rw [Finset.card_insert_of_notMem hc,hs] at ends
  change List.Forall₂ _ paths [a,b,c] at ends
  cases ends with
  | cons hp rest =>
    cases rest with
    | cons hq rest =>
      cases rest with
      | cons hr rest =>
        cases rest
        rename_i p q r
        have cm : c ∈ r := by
          obtain ⟨t,ht⟩ := List.getLast?_eq_some_iff.mp hr.2
          simp [ht]
        change (p ++ (q ++ (r ++ []))).Nodup at nd
        simp only [List.append_nil,List.nodup_append] at nd
        have pc : p.head? ≠ some c := fun he =>
          nd.2.2 c (hm he) c (List.mem_append_right _ cm) rfl
        have qc : q.head? ≠ some c := fun he =>
          nd.2.1.2.2 c (hm he) c cm rfl
        simp only [List.mem_cons,List.not_mem_nil,or_false,
          or_and_right,exists_or,exists_eq_left,Finset.mem_insert] at heads
        have rc : r.head? = some c := by
          have := (heads c).mpr (.inl rfl)
          grind
        refine ⟨by simp [hs], [p,q], ?_, ?_, ?_⟩
        · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using
            (List.nodup_append.mpr ⟨nd.1,nd.2.1.1,fun _ h1 _ h2 =>
              nd.2.2 _ h1 _ (List.mem_append_left _ h2)⟩ : (p ++ q).Nodup)
        · intro x
          simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,
            exists_or,exists_eq_left]
          specialize heads x
          grind
        · rw [hs]
          exact .cons hp (.cons hq .nil)

abbrev L := Bool × Bool
abbrev Vtx := Option (Bool ⊕ L)
def up : Vtx → Vtx
  | some (.inr x) => some (.inl x.1)
  | _ => none
def T : RootedTree Vtx where
  root := none
  parent := up
  parent_root := rfl
  reaches_root := by
    rintro (_ | (b | x)) <;> exact ⟨2,rfl⟩
def leaves : L ↪ Vtx := ⟨fun x => some (.inr x), by intro x y; simp⟩
def branch (b : Bool) : Edge T := ⟨some (.inl b),by change some _ ≠ none; simp⟩
def reward (j : ℕ) : ℤ := if j = 0 then 0 else 1
noncomputable def phi (e : Edge T) (j : ℕ) : ℤ := by
  classical
  exact (if e = branch false then reward j else 0) +
    (if e = branch true then reward j else 0)

lemma desc (b : Bool) (x : L) :
    (∃ n : ℕ, T.parent^[n] (leaves x) = (branch b).val) ↔ x.1 = b := by
  constructor
  · rintro ⟨(_|_|n),h⟩
    · cases h
    · change some (Sum.inl x.1 : Bool ⊕ L) = some (.inl b) at h
      simpa using h
    · rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at h
      change up^[n] none = some (.inl b) at h
      rw [Function.iterate_fixed (show up none = none from rfl)] at h
      cases h
  · intro h; exact ⟨1,by change some (Sum.inl x.1 : Bool ⊕ L) = some (.inl b); rw [h]⟩

lemma score_eq (S : Finset L) :
    score T leaves phi S =
      reward (S.filter (fun x => x.1 = false)).card +
      reward (S.filter (fun x => x.1 = true)).card := by
  classical
  have aux (b : Bool) : descendantCount T leaves (branch b) S =
      (S.filter (fun x => x.1 = b)).card := by
    unfold descendantCount
    congr 1
    exact Finset.filter_congr (fun x _ => desc b x)
  simp [score,phi,Finset.sum_add_distrib,Finset.sum_ite_eq',aux]

def pair (b : Bool) : Finset L := {(b,false),(b,true)}
lemma pair_card (b) : (pair b).card = 2 := by simp [pair]

lemma upper (S : Finset L) : score T leaves phi S ≤ 2 := by
  rw [score_eq]
  unfold reward
  split <;> split <;> decide

lemma triple (x : L) : score T leaves phi (insert x (pair (!x.1))) = 2 := by
  rw [score_eq]
  rcases x with ⟨b,c⟩
  cases b <;> cases c <;> decide

lemma singlePair (b : Bool) : score T leaves phi (pair b) = 1 := by
  rw [score_eq]
  cases b <;> decide

lemma mixed : score T leaves phi {(false,false),(true,true)} = 2 := by
  rw [score_eq]
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop.{0,0,0} := by
  intro h
  have hl : ∀ x, IsLeaf T (leaves x) := by
    intro x y _
    rcases y with _ | (b | z) <;> intro eq <;> cases eq
  have conc : ∀ (e : Edge T) (j : ℕ), 1 ≤ j →
      j < descendantCount T leaves e Finset.univ →
      phi e (j - 1) - phi e j ≤ phi e j - phi e (j + 1) := by
    intro e j hj _
    unfold phi reward
    split_ifs <;> omega
  obtain ⟨arc,ts,_,ok⟩ := h Vtx L ℤ (fun a b c hab => by omega) T leaves hl phi conc
  have triples (x : L) : HasLinkage arc ts (insert x (pair (!x.1))) := by
    apply (ok _).mp
    intro S _
    rw [triple]
    exact upper S
  have absent (x : L) : x ∉ pair (!x.1) := by
    rcases x with ⟨b,c⟩
    cases b <;> cases c <;> decide
  have len := (triples (false,false)).1
  rw [Finset.card_insert_of_notMem (absent _),pair_card] at len
  obtain _ | ⟨a,ts⟩ := ts
  · simp at len
  obtain _ | ⟨b,ts⟩ := ts
  · simp at len
  obtain _ | ⟨c,ts⟩ := ts
  · simp at len
  have link := dropThird (absent c) (pair_card _) (triples c)
  have wrong := (ok _).mpr link {(false,false),(true,true)} (by rw [pair_card]; decide)
  rw [mixed,singlePair] at wrong
  omega
