import OMAStatements.S_mo_444983

/-! Credit: @WahajAB.

Separate the reconstruction problem by the smaller Durfee square. Cell
coordinates start at zero, so membership of (r,r) is the existence of an
(r+1)-by-(r+1) square. -/

namespace OMA.R_mo_444983_R3

open OMA.S_mo_444983 (ext)

/-- At least one of the two diagrams has Durfee rank at most two. -/
def H1 : Prop :=
  ∀ μ ν : YoungDiagram,
    ((2, 2) ∉ μ ∨ (2, 2) ∉ ν) →
    (∀ k : ℕ, ext μ k = ext ν k) → ν = μ ∨ ν = μ.transpose

/-- The smaller Durfee rank is exactly three. -/
def H2 : Prop :=
  ∀ μ ν : YoungDiagram,
    (2, 2) ∈ μ → (2, 2) ∈ ν → ((3, 3) ∉ μ ∨ (3, 3) ∉ ν) →
    (∀ k : ℕ, ext μ k = ext ν k) → ν = μ ∨ ν = μ.transpose

/-- Both diagrams contain a four-by-four square. -/
def H3 : Prop :=
  ∀ μ ν : YoungDiagram,
    (3, 3) ∈ μ → (3, 3) ∈ ν →
    (∀ k : ℕ, ext μ k = ext ν k) → ν = μ ∨ ν = μ.transpose

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_444983.main := by
  intro h1 h2 h3 μ ν he
  classical
  by_cases hμ : (2, 2) ∈ μ
  · by_cases hν : (2, 2) ∈ ν
    · by_cases hμ' : (3, 3) ∈ μ
      · by_cases hν' : (3, 3) ∈ ν
        · exact h3 μ ν hμ' hν' he
        · exact h2 μ ν hμ hν (Or.inr hν') he
      · exact h2 μ ν hμ hν (Or.inl hμ') he
    · exact h1 μ ν (Or.inr hν) he
  · exact h1 μ ν (Or.inl hμ) he

end OMA.R_mo_444983_R3
