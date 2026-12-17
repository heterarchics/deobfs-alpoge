import Proofs.lattice_matrix_transfer
import Proofs.theta_lattice_polarization

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.polarization_and_intertwining_lift
open Matrix
open matrix_quadratic_form_bounds (fin_g_coproduct)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem quadratic_form_entry {I : Type} [Fintype I] {f : I → Matrix α (fin_g_coproduct h) ℚ} {S : Matrix (fin_g_coproduct g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem linear_map_preserves_reduction {W : matrix_quadratic_form_bounds.valuation_ring_structure h} (s : W ∈ matrix_quadratic_form_bounds.symm_implies h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (fin_g_coproduct h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : fin_g_coproduct h → ℚ,
      (P *ᵥ fun i => ((integer_matrix_cocycle ℚ f *ᵥ x) i : ℂ)) = N *ᵥ matrix_quadratic_form_bounds.tau_matrix W *ᵥ fun i => ((D • x) i : ℂ)) :
    integer_matrix_cocycle ℝ f * -matrix_quadratic_form_bounds.cast_to_complex W = j * integer_matrix_cocycle ℝ f := by
  have a : P * integer_matrix_cocycle ℂ f = (D : ℂ) • (N * matrix_quadratic_form_bounds.tau_matrix W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : fin_g_coproduct h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (integer_matrix_cocycle ℝ f).map Complex.ofReal = integer_matrix_cocycle ℂ f := by ext; simp
  have b : P * (integer_matrix_cocycle ℝ f * -matrix_quadratic_form_bounds.cast_to_complex W).map Complex.ofReal = P * (j * integer_matrix_cocycle ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      mul_toC_eq_negI_smul s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (integer_matrix_cocycle ℝ f * -matrix_quadratic_form_bounds.cast_to_complex W) p q) (a₂ := fun p => (j * integer_matrix_cocycle ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem growth_estimate {f : Matrix α (fin_g_coproduct h) ℤ} {ρ : Matrix α α modular_family_torsion} {U : matrix_quadratic_form_bounds.real_matrix h modular_family_torsion} {u : ℕ → matrix_quadratic_form_bounds.real_matrix h ℤ}
    (e : ∀ N : ℕ+, decode_index N U = integer_matrix_cocycle (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : fin_g_coproduct h → ℤ),
      decode_index N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    integer_matrix_cocycle modular_family_torsion f * U = ρ * integer_matrix_cocycle modular_family_torsion f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [decode_index, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (restricted_product_properties_main : restricted_product_properties) {σ} {W : matrix_quadratic_form_bounds.valuation_ring_structure h} {u} (mk : matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ W W u) :
    ∃ U : matrix_quadratic_form_bounds.real_matrix h modular_family_torsion, ∀ N : ℕ+, decode_index N U = integer_matrix_cocycle (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (restricted_product_properties_main.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.zmod_cast_compatibility N N' N'.2 d a b)

end complex_torus_lattice.P.polarization_and_intertwining_lift
