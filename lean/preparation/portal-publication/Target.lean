import Mathlib

open scoped BigOperators

/-- The elements that occur in exactly one cycle with an index in `active`. -/
def CorryActivityOrder.uniqueUnion {n g : ℕ}
    (C : Fin g → Finset (Fin n)) (active : Finset (Fin g)) : Finset (Fin n) :=
  Finset.univ.filter fun e => (active.filter fun i => e ∈ C i).card = 1

/-- Definitions 3.1 and 3.3, for a matroid with ground set `Fin n`.
The unique-union condition also rules out repeated members. -/
def CorryActivityOrder.IsCycleSystem {n g : ℕ}
    (M : Matroid (Fin n)) (C : Fin g → Finset (Fin n)) : Prop :=
  (∃ B : Finset (Fin n), M.IsBase (B : Set (Fin n)) ∧ g = n - B.card) ∧
  (∀ i e, e ∈ C i →
    ∃ D : Finset (Fin n), M.IsCircuit (D : Set (Fin n)) ∧ e ∈ D ∧ D ⊆ C i) ∧
  ∀ active : Finset (Fin g), active.Nonempty →
    ¬ M.Indep (CorryActivityOrder.uniqueUnion C active : Set (Fin n))

/-- Definition 4.1. -/
def CorryActivityOrder.IsCoparking {n g : ℕ}
    (C : Fin g → Finset (Fin n)) (a : Fin g → ℕ) : Prop :=
  ∀ active : Finset (Fin g), active.Nonempty →
    ∃ i ∈ active, a i < (C i ∩ CorryActivityOrder.uniqueUnion C active).card

/-- Algorithm 2 in Section 5.2, with elements ordered by their ranks under `order`.
Each step removes the chosen element from the union of the active cycles,
so `n` steps suffice from the initial state. The increments accumulate
as the recursion returns. -/
noncomputable def CorryActivityOrder.basisToCoparking {n g : ℕ}
    (order : Equiv.Perm (Fin n)) (B : Finset (Fin n)) :
    ℕ → Finset (Fin g) → (Fin g → Finset (Fin n)) → Option (Fin g → ℕ)
  | 0, active, _ => if active = ∅ then some (fun _ => 0) else none
  | steps + 1, active, C =>
    if active = ∅ then some (fun _ => 0)
    else
      let ranks := (CorryActivityOrder.uniqueUnion C active).map order.toEmbedding
      if h : ranks.Nonempty then
        let e := order.symm (ranks.max' h)
        let containing := active.filter fun i => e ∈ C i
        if hi : containing.Nonempty then
          let i := containing.max' hi
          if e ∈ B then
            let nextCycles := fun j => if j = i then (C j).erase e else C j
            (CorryActivityOrder.basisToCoparking order B steps active nextCycles).map fun a j =>
              if j = i then a j + 1 else a j
          else CorryActivityOrder.basisToCoparking order B steps (active.erase i) C
        else none
      else none

/-- Internal passivity in Section 6.3, using the same ranks as Algorithm 2. -/
noncomputable def CorryActivityOrder.internalPassiveCount {n : ℕ}
    (M : Matroid (Fin n)) (order : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : ℕ := by
  classical
  exact (B.filter fun e =>
    ∃ f : Fin n, f ∉ B ∧ order f < order e ∧
      M.IsBase (↑(insert f (B.erase e)) : Set (Fin n))).card

/-- Corry, Dochtermann, McClain, Perkinson and Yi, Question 6.7. -/
def wishpool_target_prop : Prop :=
  ∀ (n g : ℕ) (M : Matroid (Fin n)) (C : Fin g → Finset (Fin n)),
    M.E = Set.univ →
    CorryActivityOrder.IsCycleSystem M C →
    ∃ order : Equiv.Perm (Fin n), ∀ B : Finset (Fin n),
      M.IsBase (B : Set (Fin n)) →
      ∃ a : Fin g → ℕ,
        CorryActivityOrder.basisToCoparking order B n Finset.univ C = some a ∧
        CorryActivityOrder.IsCoparking C a ∧
        (∑ i : Fin g, a i) = CorryActivityOrder.internalPassiveCount M order B
