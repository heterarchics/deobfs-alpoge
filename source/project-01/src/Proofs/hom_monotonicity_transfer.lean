import Proofs.lattice_matrix_transfer

set_option autoImplicit false
noncomputable section

namespace complex_torus_lattice.P.monomial_key
open Matrix

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem mono {L : graded_system Γ ι} {L' : graded_system Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} (h : a ∈ Hom L L' ⊤) :
    a ∈ Hom L L' Δ := by
  obtain ⟨h1, h2⟩ := h
  show integer_matrix_cocycle ℝ a * L.j = L'.j * integer_matrix_cocycle ℝ a ∧ ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion a * L.ρ s = L'.ρ s * integer_matrix_cocycle modular_family_torsion a
  exact ⟨h1, fun s _ => h2 s (Subgroup.mem_top s)⟩

theorem comp {L₁ : graded_system Γ ι} {L₂ : graded_system Γ κ} {L₃ : graded_system Γ μ} {Δ : Subgroup Γ} {a : Matrix μ κ ℤ}
    {b : Matrix κ ι ℤ} (ha : a ∈ Hom L₂ L₃ Δ) (hb : b ∈ Hom L₁ L₂ Δ) : a * b ∈ Hom L₁ L₃ Δ := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨box_power, box_scalar_multiple⟩ := hb
  show integer_matrix_cocycle ℝ (a * b) * L₁.j = L₃.j * integer_matrix_cocycle ℝ (a * b) ∧
    ∀ s ∈ Δ, integer_matrix_cocycle modular_family_torsion (a * b) * L₁.ρ s = L₃.ρ s * integer_matrix_cocycle modular_family_torsion (a * b)
  refine ⟨?_, fun s hs => ?_⟩
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, box_power, ← Matrix.mul_assoc, a1, Matrix.mul_assoc]
  · rw [int_matrix_cast_mul, Matrix.mul_assoc, box_scalar_multiple s hs, ← Matrix.mul_assoc, a2 s hs, Matrix.mul_assoc]

end complex_torus_lattice.P.monomial_key

open complex_torus_lattice complex_torus_lattice.P.monomial_key Matrix in
theorem complex_torus_lattice.P.F_b_relation (hS : stabilizer_factorization) : derivation_spanning_property := by
  intro Γ ι _ _ _ L Δ X hF n H hH
  obtain ⟨L₁, T, hT, T', hT', h1, h2, hΛ⟩ := hS Γ ι L n H hH
  obtain ⟨N, hNX, valuation_bound_submodule, hP⟩ := hF L₁ ⟨rfl, T, hT, n, n.pos, T', h1⟩
  refine ⟨N, valuation_bound_submodule, hNX, fun x hx => ?_⟩
  have hq : ∀ i, ∃ q : ι → ℤ, x *ᵥ (fun b => T b i) = (n : ℕ) • (T *ᵥ q) := by
    intro i
    have hc : (fun b => T b i) = T *ᵥ Pi.single i 1 := by
      ext b; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    obtain ⟨m', hm', he⟩ := hx (fun b => T b i) ((hΛ _).2 ⟨_, hc⟩)
    obtain ⟨q, rfl⟩ := (hΛ m').1 hm'
    exact ⟨q, he⟩
  choose q hq using hq
  let x₁ : Matrix ι ι ℤ := Matrix.of fun a i => q i a
  have h_prod_ne_zero : x * T = (n : ℕ) • (T * x₁) := by
    ext a i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, x₁] using congrFun (hq i) a
  have h3 : T * x₁ * T' = x := by
    have e : (n : ℕ) • (T * x₁ * T') = (n : ℕ) • x := by
      rw [← smul_mul_assoc, ← h_prod_ne_zero, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.mul_one]
    ext a b
    have := congrFun (congrFun e a) b
    simpa [n.ne_zero] using this
  obtain ⟨y₁, hy₁, hy⟩ := hP x₁
  refine ⟨T * y₁ * T', comp (comp (mono hT) hy₁) (mono hT'), fun m hm => ?_, fun z hz => ?_⟩
  · obtain ⟨q', rfl⟩ := (hΛ m).1 hm
    refine ⟨T *ᵥ (y₁ *ᵥ q'), (hΛ _).2 ⟨_, rfl⟩, ?_⟩
    have e : T * y₁ * T' * T = (n : ℕ) • (T * y₁) := by
      rw [Matrix.mul_assoc (T * y₁), h1, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mulVec_mulVec, e, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  · have hz₁ : T' * z * T ∈ Hom L₁ L₁ Δ := comp (comp (mono hT') hz) (mono hT)
    rw [← h3, show (N • (T * x₁ * T') - T * y₁ * T') * z = T * ((N • x₁ - y₁) * (T' * z)) by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, smul_mul_assoc, Matrix.mul_smul],
      Matrix.trace_mul_comm, Matrix.mul_assoc]
    exact hy _ hz₁
