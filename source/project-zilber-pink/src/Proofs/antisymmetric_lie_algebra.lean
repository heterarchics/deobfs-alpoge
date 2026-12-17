import Proofs.transfer_structure_congruence
import Proofs.trace_pairing_positivity
import Proofs.commutator_complex_structure
import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
open Matrix automorphic_forms_lie_algebra.B
open matrix_quadratic_form_bounds (matrix_over triplet_structure fin_g_coproduct multiplicative_submultiplicative anti_commutes_with_J symm_implies cast_to_complex omega_is_good toR approx_mod_integer inverse_sq_list symplectic_action_axiom analytic_coordinate_subalgebra)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem fin4_to_finsupp {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  matrix_bilinear_form_injective fun _ v => congrArg _ (h v)
def alternating_bilinear_form_siegel_parabolic_covering : (fin_g_coproduct g → R) →ₗ[R] (fin_g_coproduct g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem bilin_form_eq_matvec (u v : fin_g_coproduct g → R) : alternating_bilinear_form_siegel_parabolic_covering u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem bilin_form_antisymmetric (u v : fin_g_coproduct g → R) : alternating_bilinear_form_siegel_parabolic_covering u v = -alternating_bilinear_form_siegel_parabolic_covering v u := by
  rw [bilin_form_eq_matvec, bilin_form_eq_matvec, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem bilin_form_J_negation (u v : fin_g_coproduct g → R) : alternating_bilinear_form_siegel_parabolic_covering u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [bilin_form_eq_matvec, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem eval_one_iff_mem_span {A : matrix_over g R} : anti_commutes_with_J A ↔ ∀ u v, alternating_bilinear_form_siegel_parabolic_covering (A *ᵥ u) v = -alternating_bilinear_form_siegel_parabolic_covering u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = alternating_bilinear_form_siegel_parabolic_covering (A *ᵥ u) v + alternating_bilinear_form_siegel_parabolic_covering u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, bilin_form_eq_matvec, bilin_form_eq_matvec]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => matrix_bilinear_form_injective fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure : Submodule R (matrix_over g R) where
  carrier := {A | anti_commutes_with_J A}
  add_mem' := fun {A B} (a : anti_commutes_with_J A) (b : anti_commutes_with_J B) => show anti_commutes_with_J (A + B) by
    unfold anti_commutes_with_J at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show anti_commutes_with_J 0 by simp [anti_commutes_with_J]
  smul_mem' := fun c A (a : anti_commutes_with_J A) => show anti_commutes_with_J (c • A) by
    unfold anti_commutes_with_J at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem commutator_of_antisymmetric {A B : matrix_over g R} (a : anti_commutes_with_J A) (b : anti_commutes_with_J B) : anti_commutes_with_J (A * B - B * A) := by
  unfold anti_commutes_with_J at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem J_antisymmetry : anti_commutes_with_J (J (Fin g) R) := by rw [anti_commutes_with_J, J_transpose, neg_mul, neg_add_cancel]
theorem antisymmetric_map {S : Type} [CommRing S] (f : R →+* S) {A : matrix_over g R} (a : anti_commutes_with_J A) : anti_commutes_with_J (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem vecMulVec_mulVec_2 (u v w : fin_g_coproduct g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def e_is_idempotent (u v : fin_g_coproduct g → R) : matrix_over g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem antisym_outer_product_mulVec (u v z : fin_g_coproduct g → R) : e_is_idempotent u v *ᵥ z = alternating_bilinear_form_siegel_parabolic_covering v z • u + alternating_bilinear_form_siegel_parabolic_covering u z • v := by
  rw [e_is_idempotent, ← mulVec_mulVec, add_mulVec, vecMulVec_mulVec_2, vecMulVec_mulVec_2, bilin_form_eq_matvec, bilin_form_eq_matvec]
theorem antisym_outer_product_symm (u v : fin_g_coproduct g → R) : e_is_idempotent u v = e_is_idempotent v u := by rw [e_is_idempotent, e_is_idempotent, add_comm]
theorem antisym_outer_product_is_antisymmetric (u v : fin_g_coproduct g → R) : anti_commutes_with_J (e_is_idempotent u v) := eval_one_iff_mem_span.2 fun a b => by
  simp only [antisym_outer_product_mulVec, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [bilin_form_antisymmetric a u, bilin_form_antisymmetric a v]; ring
theorem antisym_outer_product_commutator {A : matrix_over g R} (a : anti_commutes_with_J A) (u v : fin_g_coproduct g → R) : A * e_is_idempotent u v - e_is_idempotent u v * A = e_is_idempotent (A *ᵥ u) v + e_is_idempotent u (A *ᵥ v) :=
  fin4_to_finsupp fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, antisym_outer_product_mulVec, mulVec_add, mulVec_smul, eval_one_iff_mem_span.1 a]
    module
theorem antisym_outer_product_conjugation (u : fin_g_coproduct g → R) (A : matrix_over g R) : e_is_idempotent u u * A * e_is_idempotent u u = (2 * alternating_bilinear_form_siegel_parabolic_covering u (A *ᵥ u)) • e_is_idempotent u u := fin4_to_finsupp fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, antisym_outer_product_mulVec, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem antisym_outer_product_sub_left (u u' v : fin_g_coproduct g → R) : e_is_idempotent (u - u') v = e_is_idempotent u v - e_is_idempotent u' v := fin4_to_finsupp fun z => by
  simp only [sub_mulVec, antisym_outer_product_mulVec, map_sub, LinearMap.sub_apply]; module
theorem antisym_outer_product_smul_left (c : R) (u v : fin_g_coproduct g → R) : e_is_idempotent (c • u) v = c • e_is_idempotent u v := fin4_to_finsupp fun z => by
  simp only [smul_mulVec, antisym_outer_product_mulVec, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def threshold_count (b : Fin n → matrix_over g ℤ) : vec_2 n R →ₗ[R] matrix_over g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → matrix_over g ℤ}
theorem rank_equals_kR (x : vec_2 n R) : threshold_count R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem coord_map_ring_hom {S : Type} [CommRing S] (f : R →+* S) (x : vec_2 n R) : (threshold_count R b x).map f = threshold_count S b (f ∘ x) := by
  ext p q; simp [rank_equals_kR, Matrix.sum_apply]
end
structure lie_algebra_basis_structure (L : structure_alt_jac n) (b : Fin n → matrix_over g ℤ) : Prop where
  inj : Function.Injective (threshold_count ℤ b)
  sp : ∀ i, anti_commutes_with_J (b i)
  surjectivity_alpha : ∀ A, anti_commutes_with_J A → ∃ a, threshold_count ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem energy_vector (g : ℕ) : ∃ (n : ℕ) (L : structure_alt_jac n) (b : Fin n → matrix_over g ℤ), lie_algebra_basis_structure L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (matrix_over g ℤ)) (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g ℤ)
  let b : Fin n → matrix_over g ℤ := fun i => (B i).1
  have e : ∀ a, threshold_count ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (threshold_count ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have surjectivity_alpha : ∀ A, anti_commutes_with_J A → ∃ a, threshold_count ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => surjectivity_alpha (b i * b j - b j * b i) (commutator_of_antisymmetric (B i).2 (B j).2)
  have z : ∀ x, threshold_count ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, threshold_count ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * threshold_count ℤ b x - threshold_count ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => fin4_to_finsupp fun x => inj ?_⟩, b, inj, fun i => (B i).2, surjectivity_alpha, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : structure_alt_jac n} {b : Fin n → matrix_over g ℤ} (h : lie_algebra_basis_structure L b)
include h
section
variable {R : Type} [CommRing R]
theorem lie_algebra_basis_structure.commutator_x (x y : vec_2 n R) : threshold_count R b (ad L R x *ᵥ y) = threshold_count R b x * threshold_count R b y - threshold_count R b y * threshold_count R b x :=
  automorphic_forms_lie_algebra.B.commutator_x _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem lie_algebra_basis_structure.coord_is_special (x : vec_2 n R) : anti_commutes_with_J (threshold_count R b x) :=
  rank_equals_kR (b := b) x ▸ (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).sum_mem fun i _ => (antisymmetric_submodule_symmetric_maps_and_von_mangoldt_structure g R).smul_mem (x i) (antisymmetric_map (Int.castRingHom R) (h.sp i))
end
theorem lie_algebra_basis_structure.coord_injective_zmod {N : ℕ} (p : 0 < N) : Function.Injective (threshold_count (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, threshold_count ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((coord_map_ring_hom (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : threshold_count ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.surjectivity_alpha (of B) (by
    have := h.coord_is_special a
    rw [e', anti_commutes_with_J, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem lie_algebra_basis_structure.coord_injective : Function.Injective (threshold_count R b) := by
  have a : LinearIndependent ℤ fun i (p : fin_g_coproduct g × fin_g_coproduct g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [rank_equals_kR, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [rank_equals_kR, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem lie_algebra_basis_structure.coord_surjective_onto_special {A : matrix_over g R} (a : anti_commutes_with_J A) : ∃ x, threshold_count R b x = A := by
  have e : ∀ S : matrix_over g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (threshold_count R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.surjectivity_alpha (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [anti_commutes_with_J, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : matrix_over g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have ring_int_embedding : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : matrix_over g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← coord_map_ring_hom, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, ring_int_embedding, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold anti_commutes_with_J at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem bilinear_form_self_zero_bilinear_form_shift_operator (u : fin_g_coproduct g → R) : alternating_bilinear_form_siegel_parabolic_covering u u = 0 := CharZero.eq_neg_self_iff.1 (bilin_form_antisymmetric u u)
omit [CharZero R] in
theorem pairing_nonzero_has_inverse {w : fin_g_coproduct g → R} (h : w ≠ 0) : ∃ z, alternating_bilinear_form_siegel_parabolic_covering w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [bilin_form_J_negation, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem pairing_left_cancel {r w : fin_g_coproduct g → R} (h : w ≠ 0) (e : e_is_idempotent r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := pairing_nonzero_has_inverse h
  have a := antisym_outer_product_mulVec r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (alternating_bilinear_form_siegel_parabolic_covering · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem centralizer_zero {A : matrix_over g R} (a : anti_commutes_with_J A) (h : ∀ u, u ≠ 0 → A * e_is_idempotent u u - e_is_idempotent u u * A = 0) : A = 0 := fin4_to_finsupp fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [antisym_outer_product_commutator a, antisym_outer_product_symm u, ← two_smul R] at this
  rw [pairing_left_cancel z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem coord_int_to_rat {b : Fin n → matrix_over g ℤ} (a : vec_2 n ℤ) : omega_is_good (threshold_count ℤ b a) = threshold_count ℚ b (cast_vec_int_to_rat a) := coord_map_ring_hom (Int.castRingHom ℚ) a
theorem coord_rat_to_real {b : Fin n → matrix_over g ℤ} (a : vec_2 n ℚ) : toR (threshold_count ℚ b a) = threshold_count ℝ b (int_to_rat_coe a) := coord_map_ring_hom (Rat.castHom ℝ) a
theorem intEmbed_injective : Function.Injective (omega_is_good : matrix_over g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem rat_coord_map_injective : Function.Injective (toR : matrix_over g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem good_theta_instance {B : matrix_over g ℤ} (h : anti_commutes_with_J (omega_is_good B)) : anti_commutes_with_J B := intEmbed_injective (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem eval_single_eq_coeff {b : Fin n → matrix_over g ℤ} (i : Fin n) : threshold_count ℚ b (Pi.single i 1) = omega_is_good (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem rat_cast_map_compat {R : Type} [Field R] [CharZero R] (B : matrix_over g ℤ) : (omega_is_good B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure main_structure_graded_algebra_evaluation_complex (D : data_bundle_almost_complex_lattice_automorphic) (b : Fin D.n → matrix_over g ℤ) (π : triplet_structure g → vec_2 D.n ℝ) : Prop extends lie_algebra_basis_structure D.L b where
  bij : Set.BijOn π (symm_implies g) D.X
  cast_to_complex : ∀ τ ∈ symm_implies g, cast_to_complex τ = (2 : ℝ) • threshold_count ℝ b (π τ)
theorem good_config_implies_basis {D : data_bundle_almost_complex_lattice_automorphic} {ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_over g ℚ} {π} (h : is_valid_representation_pair D ρ π) : ∃ b, ρ = threshold_count ℚ b ∧ main_structure_graded_algebra_evaluation_complex D b π := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [cast_vec_int_to_rat, e]⟩
  obtain rfl : ρ = threshold_count ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, eval_single_eq_coeff]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := cast_vec_int_to_rat x) (a₂ := cast_vec_int_to_rat y) (by
    rw [← coord_int_to_rat, ← coord_int_to_rat, e])) i), fun i => good_theta_instance ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => intEmbed_injective ?_⟩, h5,
    fun τ t => (reduction_coordinate_height_dichotomy τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, rat_cast_map_compat]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (antisymmetric_map (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, intEmbed_injective ((coord_int_to_rat c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← matrix_quadratic_form_bounds.poly_q.int_to_rat_mul, ← matrix_quadratic_form_bounds.poly_q.int_to_rat_mul] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (coord_int_to_rat (b := b) fun k => D.L.c i k j).symm
    rw [ad_eq_linear_map, ad_linear_map_simultaneous_diagonalization_lie, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem zero_is_symplectic (l1 : inverse_sq_list) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (pt : automorphic_forms_lie_algebra.hodge_locus_property) (on : automorphic_forms_lie_algebra.local_trivialization_exists) : valid_pair_exists_for_all_g := fun g => by
  obtain ⟨n, L, b, h⟩ := energy_vector g
  have p0 : ∀ τ, ∃ x, τ ∈ symm_implies g → cast_to_complex τ = (2 : ℝ) • threshold_count ℝ b x := fun τ => by
    by_cases t : τ ∈ symm_implies g
    · obtain ⟨x, hx⟩ := h.coord_surjective_onto_special ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : automorphic_forms_lie_algebra.group_action_separation_structure L (π τ₀) g 0 := ⟨fun i => omega_is_good (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.coord_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => antisymmetric_map (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, rank_equals_kR]; simp only [rat_cast_map_compat])⟩
  have io : ∀ x, c.matrix_update_algebra_hom x = (2 : ℝ) • threshold_count ℝ b x := fun x => by
    rw [card_eq_double, z_linear_map_apply, Fin.sum_univ_zero, add_zero, rho_linear_map_apply, rank_equals_kR]; simp only [c, rat_cast_map_compat]
  have matrix_compatibility_under_map : ∀ τ ∈ symm_implies g, c.morphism_compatibility_structure τ (π τ) := fun τ t => tau_relation_implies c l1 t ((hπ τ t).trans (io _).symm)
  have o := matrix_compatibility_under_map _ t₀
  have m : π τ₀ ∈ special_mu_set L := open automorphic_forms_lie_algebra.trace_pairing_positivity in
    ⟨uniform_ball c (norm_x_equals_neg_one l1 o), .of_dotProduct_mulVec_pos (is_K ad_trace_form_symmetric (ad_antisymmetry_simultaneous_diagonalization_lie _)) fun y y0_in_domain_X => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, ad_trace_bilinear_form, ← trace_neg, ← mul_neg]
      refine zero_from_trace_condition (negative_c_times_J_posdef l1 choice_cp_log_q_bound o) ?_ fun e => y0_in_domain_X (h.coord_injective ((centralizer_zero (h.coord_is_special y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := ad_L_antisymmetry c y
        have b := ad_L_commute_with_J c (norm_x_equals_neg_one l1 o) y
        change _ = _ * -ad L ℝ (coefficient_true_branch L _ *ᵥ y)
        generalize ad L ℝ (coefficient_true_branch L _ *ᵥ y) = E at *
        generalize coefficient_true_branch L _ = θ at *
        linear_combination (norm := noncomm_ring) list_to_fin_function c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.coord_surjective_onto_special (antisym_outer_product_is_antisymmetric u u)
        rw [← hx, ← h.commutator_x, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, threshold_count ℚ b, π, h.coord_injective, fun A => ⟨h.coord_surjective_onto_special, fun ⟨x, e⟩ => e ▸ h.coord_is_special x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (coord_int_to_rat c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.commutator_x,
    ⟨fun τ t => automorphic_forms_lie_algebra.trace_pairing_positivity.x_in pt m (matrix_compatibility_under_map τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [eval_single_eq_coeff, toR, rat_cast_map_compat]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.surjectivity_alpha B (good_theta_instance (e ▸ h.coord_is_special a))
    exact ⟨c, h.coord_injective (e.trans (coord_int_to_rat c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, embed_injective_lie_algebra_adjoint_properties c ((matrix_compatibility_under_map τ o.1.1).2.symm.trans o.2)⟩

end almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups
