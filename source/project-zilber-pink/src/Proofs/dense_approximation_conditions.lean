import Proofs.scaled_hom_stabilizer
import Proofs.gauss_sum_transcendence_2
import Proofs.polynomial_growth_closure_2
import Proofs.eigenbasis_diagonalization
import Proofs.integer_matrix_embedding
import Proofs.matrix_modular_equivalence
import Proofs.analytic_section_main
import Proofs.annihilator_pairing_span
import Proofs.pairing_compatibility_lie
import Proofs.adjoint_invariant_subspace
import Proofs.automorphism_sequence_convergence
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.LT.A (B b_eq_ad_mul_vec integer_cast_bound_at_level complex_exponential_at_rational int_ad_mul_compat_complex int_matrix_mul_compat_complex fixes_standard_basis_polarization_weight_structure_2 rational_ad_mul_compat_complex maps_into_submodule)
open almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors (span_le_iff mem_span_iff_x bilinear_on_spans integrality_conditions_main)
open almost_complex_lattice_automorphic.transfer_structure_congruence (algebraic_structure_data_centralizer_adjoin_approximation map_int_to_rat embedding_mul_vec embedding_injective_transfer_structure_congruence exists_common_denominator_for_two_vectors exists_common_denominator_for_two_matrices spectral_sl2_analytic transfer_structure_transfer_structure_congruence Pair respects_quadratic_scaling reindex_family_via_equiv_structure_transfer_via_reindexing probability_x congruent_mod_N_refl)
open almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 (mul_integral_extension_automorphism_2 ad_compatibility_int_rational)
open almost_complex_lattice_automorphic.matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data good_submodule_condition growth_param_conditions le_pow_base_bound)
open almost_complex_lattice_automorphic.Top.U (matrix_rat_cast_vec_mul)

variable {n m N p : ℕ} {L : structure_alt_jac n}
section
variable {P : ℕ → ValuationSubring ℂ → Prop} {R R' : ∀ p, transcendental_witness p → Prop}
theorem ab_iff_val_membership (h : holds_for_all_large_primes_def P) : contraction_like_map fun p v => P p v.V := h.imp fun _ a => ⟨a.1, fun p b c V d _ => a.2 p b c V d⟩
theorem ab_monotone_implication (h : contraction_like_map R) (k : ∀ p v, p.Prime → R p v → R' p v) : contraction_like_map R' :=
  h.imp fun _ a => ⟨a.1, fun p b c V d l => k p _ b (a.2 p b c V d l)⟩
theorem dense_intersection (h : contraction_like_map R) (k : contraction_like_map R') : contraction_like_map fun p v => R p v ∧ R' p v := let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l t => ⟨b p i (mt (·.mul_right N) j) V l t, d p i (mt (·.mul_left M) j) V l t⟩⟩
theorem ab_bindall {ι : Type} [Finite ι] {R : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, contraction_like_map (R i)) : contraction_like_map fun p v => ∀ i, R i p v := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l t i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l t⟩
theorem dense_coprime_condition (h : 0 < N) : contraction_like_map fun p _ => N.Coprime p := ⟨N, h, fun _ a b _ _ _ => ((Nat.Prime.coprime_iff_not_dvd a).2 b).symm⟩
theorem valuation_of_prime_coprime {v : transcendental_witness p} (hp : p.Prime) (h : N.Coprime p) : v.V.valuation N = 1 :=
  matrix_quadratic_form_bounds.number_theoretic_transfer.height_bound_thue_siegel.valuation_nat_eq_one_when_coprime v.V v.lt hp ((Nat.Prime.coprime_iff_not_dvd hp).1 h.symm)
theorem dense_algebraic_membership {c : ℂ} (h : IsAlgebraic ℚ c) : contraction_like_map fun _ v => c ∈ v.V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine ab_monotone_implication (dense_coprime_condition (Int.natAbs_pos.2 d0)) fun p v a b => ?_
  have := (v.V.valuation_le_one_iff _).2 (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.integral_implies_mem_R v.V (i.smul d.sign))
  rwa [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, map_mul, Int.cast_natCast, valuation_of_prime_coprime a b, one_mul,
    v.V.valuation_le_one_iff] at this
theorem finite_index_pi {ι : Type} [Finite ι] {R : ι → ∀ p, transcendental_witness p → Prop} (h : ∀ i, group_action_analytic_solution (R i)) (k : contraction_like_map R') {Q : ∀ p, transcendental_witness p → Prop}
    (q : ∀ p v, p.Prime → (∀ i, R i p v) → R' p v → Q p v) : group_action_analytic_solution Q := by
  choose K f a using h
  exact ⟨⨆ i, K i, inferInstance, ab_monotone_implication (dense_intersection (ab_bindall a) k) fun p v b c s =>
    q p v b (fun i => c.1 i fun x t => s x (le_iSup K i t)) c.2⟩
end
theorem mul_integral_extension_automorphism_4 (A B : sq_matrix n ℚ) : le_pow_base_bound (A * B) = le_pow_base_bound A * le_pow_base_bound B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem content_sub (A B : sq_matrix n ℚ) : le_pow_base_bound (A - B) = le_pow_base_bound A - le_pow_base_bound B := map_sub (Rat.castHom ℂ).mapMatrix A B
theorem one_integral_extension_automorphism : le_pow_base_bound (1 : sq_matrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem identity_matrix_entry_in_subring (O : Subring ℂ) (i j : Fin n) : (1 : sq_matrix n ℂ) i j ∈ O := by by_cases q : i = j <;> simp [one_apply, q]
def def_null_condition (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0
theorem compose_power_map {y : vec_2 n ℂ} (h : ad L ℂ y ^ 3 = -ad L ℂ y) {a b : ℂ} (e : a ^ 2 + b ^ 2 = 2 * b) :
    parabolic_automorphism_structure L (1 + a • ad L ℂ y + b • ad L ℂ y ^ 2) := fun x => by
  have g1 := ad_cubic_commute h x
  have g2 := ad_cubic_quadratic_identity h x
  simp only [add_mulVec, one_mulVec, smul_mulVec, pow_two, pow_three, ← mulVec_mulVec, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, ad_antisymmetry_lie_algebra_adjoint_properties, mul_assoc] at h g1 g2 ⊢
  generalize ad L ℂ y = A at *
  generalize ad L ℂ x = X at *
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, h, g1, g2, mul_neg]
  match_scalars <;> first | ring1 | linear_combination e | linear_combination -e

theorem tensor_extraction (U : nat_le_mul_class n) : ∃ P : sq_matrix n ℤ, ∀ x, map_int_to_rat P *ᵥ x ∈ U ∧ (x ∈ U → map_int_to_rat P *ᵥ x = x) := by
  let f : vec_2 n ℤ →ₗ[ℤ] vec_2 n ℚ ⧸ U := U.mkQ.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℚ).compLeft (Fin n)
  have k : ∀ a, f.rangeRestrict a = 0 ↔ cast_vec_int_to_rat a ∈ U := fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero U)
  have : IsAddTorsionFree (vec_2 n ℚ ⧸ U) := .of_isTorsionFree ℚ _
  obtain ⟨s, e⟩ := Module.projective_lifting_property f.rangeRestrict .id f.surjective_rangeRestrict
  refine ⟨LinearMap.toMatrix' (.id - s ∘ₗ f.rangeRestrict), fun x => ?_⟩
  obtain ⟨d, a, -, d0, q, -⟩ := exists_common_denominator_for_two_vectors x x
  have d1 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← U.smul_mem_iff d1, ← U.smul_mem_iff (x := x) d1, ← transfer_structure_congruence.lift_factorization_existence d0, ← mulVec_smul, ← q, ← embedding_mul_vec, ← k, ← k,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  exact ⟨sub_eq_zero.2 (LinearMap.congr_fun e _).symm, fun z => by rw [z, map_zero, sub_zero]; rfl⟩

structure ideal_pair where
  O : Subring ℂ
  I : AddSubgroup ℂ
  mul : ∀ a ∈ O, ∀ b ∈ I, a * b ∈ I
  le : ∀ a ∈ I, a ∈ O
def principal_ideal_pair (O : Subring ℂ) (π : ℕ) : ideal_pair := ⟨O, O.toAddSubgroup.map (AddMonoidHom.mulLeft (π : ℂ)),
  by rintro a u _ ⟨w, v, rfl⟩; exact ⟨a * w, O.mul_mem u v, mul_left_comm _ _ _⟩, by rintro _ ⟨w, v, rfl⟩; exact mul_mem (natCast_mem O π) v⟩
def max_bound_bounded_arithmetic_instances_3_2 (V : ValuationSubring ℂ) : ideal_pair := ⟨V.toSubring, ⟨⟨⟨{a | V.valuation a < 1}, fun u v => V.valuation.map_add_lt u v⟩, by simp⟩,
  fun u => by simpa using u⟩, fun a u b v => (map_mul V.valuation a b).trans_lt
    ((mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 u)).trans_lt v), fun a u => (V.valuation_le_one_iff a).1 (le_of_lt u)⟩
def over_implies (p : ℕ) : Subring ℂ where
  carrier := {a | ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * a = z}
  mul_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, z * w, by rw [Int.cast_mul, ← e, ← f]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := fun ⟨k, z, e⟩ ⟨l, w, f⟩ => ⟨k + l, p ^ l * z + p ^ k * w, by push_cast; rw [← e, ← f]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨k, z, e⟩ => ⟨k, -z, by rw [Int.cast_neg, ← e, mul_neg]⟩
theorem equiv_power_char (p0 : p ≠ 0) {α β : sq_matrix n ℚ} : Eqv p N α β ↔ ∀ i j, (le_pow_base_bound α - le_pow_base_bound β) i j ∈ (principal_ideal_pair (over_implies p) N).I := by
  have p1 : ∀ k : ℕ, (p : ℂ) ^ k ≠ 0 := fun k => pow_ne_zero k (Nat.cast_ne_zero.2 p0)
  refine ⟨fun ⟨k, A, e⟩ i j => ⟨A i j / p ^ k, ⟨k, _, mul_div_cancel₀ _ (p1 k)⟩, ?_⟩, fun h => ?_⟩
  · show (N : ℂ) * _ = _
    rw [← mul_div_assoc, div_eq_iff (p1 k), mul_comm _ (_ ^ k)]
    simpa using (congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)).symm
  have : ∀ i j, ∃ (k : ℕ) (z : ℤ), (p : ℂ) ^ k * (le_pow_base_bound α - le_pow_base_bound β) i j = N * z := fun i j =>
    let ⟨w, ⟨k, z, e⟩, f⟩ := h i j; ⟨k, z, by rw [← f, ← e]; exact mul_left_comm _ _ _⟩
  choose k z e using this
  obtain ⟨K, b⟩ := (Set.finite_range fun x : Fin n × Fin n => k x.1 x.2).bddAbove
  refine ⟨K, of fun i j => p ^ (K - k i j) * z i j, Matrix.ext fun i j => Rat.cast_injective (α := ℂ) ?_⟩
  have := congrArg ((p : ℂ) ^ (K - k i j) * ·) (e i j)
  simp only [← mul_assoc, ← pow_add, Nat.sub_add_cancel (b ⟨(i, j), rfl⟩)] at this
  simpa [mul_assoc, mul_left_comm] using this
theorem map_mul_is_homomorphism {k : ℕ} (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (A' : algebraic_structure_data_centralizer_adjoin_approximation n k ℤ) : complex_exponential_at_rational (A * A') = complex_exponential_at_rational A * complex_exponential_at_rational A' := Matrix.map_mul (f := Int.castRingHom ℂ)
theorem of_eq_dense_approximation_module_transfer (A : sq_matrix n ℤ) : le_pow_base_bound (map_int_to_rat A) = complex_exponential_at_rational A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem frechet_deriv_mul (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) {x : vec_2 n ℤ} {z : ℤ} (h : ∀ i, z ∣ x i) (i) : z ∣ (A *ᵥ x) i :=
  show z ∣ ∑ j, A i j * x j from Finset.dvd_sum fun j _ => (h j).mul_left _
theorem e_map_i_idempotent {φ : algebraic_structure_data_centralizer_adjoin_approximation n m ℤ} {δ : sq_matrix n ℚ} {δ₁ : sq_matrix m ℚ} (e : δ * map_int_to_rat φ = map_int_to_rat φ * δ₁) : le_pow_base_bound δ * complex_exponential_at_rational φ = complex_exponential_at_rational φ * le_pow_base_bound δ₁ := by
  rw [← show Top.U.map_int_poly_to_rat ℂ (map_int_to_rat φ) = complex_exponential_at_rational φ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact (Top.U.matrix_map_rat_cast_mul δ _).symm.trans ((congrArg (Top.U.map_int_poly_to_rat ℂ) e).trans (Top.U.matrix_map_rat_cast_mul _ δ₁))
theorem map_smul_int (k : ℤ) (a : vec_2 n ℤ) : cast_vec_int_to_rat (k • a) = (k : ℚ) • cast_vec_int_to_rat a := funext fun _ => Int.cast_mul _ _
def theta_image_set (W : Submodule ℤ (vec_2 n ℤ)) : nat_le_mul_class n where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ ∃ a ∈ W, cast_vec_int_to_rat a = (d : ℚ) • x}
  add_mem' := by
    rintro x y ⟨d, d0, a, u, e⟩ ⟨d', d1, a', u', e'⟩
    refine ⟨d * d', mul_pos d0 d1, (d' : ℤ) • a + (d : ℤ) • a', add_mem (W.smul_mem _ u) (W.smul_mem _ u'), ?_⟩
    rw [show cast_vec_int_to_rat ((d' : ℤ) • a + (d : ℤ) • a') = cast_vec_int_to_rat _ + cast_vec_int_to_rat _ from funext fun _ => Int.cast_add _ _, map_smul_int, map_smul_int, e, e']
    push_cast; module
  zero_mem' := ⟨1, one_pos, 0, zero_mem _, by rw [transfer_structure_congruence.embedding_zero_transfer_structure_congruence, smul_zero]⟩
  smul_mem' := by
    rintro q x ⟨d, d0, a, u, e⟩
    exact ⟨d * q.den, mul_pos d0 q.den_pos, q.num • a, W.smul_mem _ u, by
      rw [map_smul_int, e, smul_smul, smul_smul, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, mul_comm]⟩
theorem ad_int_to_complex (a : vec_2 n ℤ) : complex_exponential_at_rational (ad L ℤ a) = ad L ℂ (integer_cast_bound_at_level a) := transfer_structure_congruence.map_matrix_adjoint_commutes L (Int.castRingHom ℂ) a
theorem LT_A_map_eq (a : vec_2 n ℤ) : LT.A.le_pow_base_bound (cast_vec_int_to_rat a) = integer_cast_bound_at_level a := funext fun _ => Rat.cast_intCast _
theorem map_adjugate_mul_vec (a b : vec_2 n ℤ) : cast_vec_int_to_rat (ad L ℤ a *ᵥ b) = ad L ℚ (cast_vec_int_to_rat a) *ᵥ cast_vec_int_to_rat b :=
  (embedding_mul_vec _ _).trans (congrArg (· *ᵥ cast_vec_int_to_rat b) (transfer_structure_congruence.map_matrix_adjoint_commutes L (Int.castRingHom ℚ) a))

namespace ideal_pair
variable (J : ideal_pair) {A : algebraic_structure_data_centralizer_adjoin_approximation m n ℂ} {x : vec_2 n ℂ}
theorem ideal_O_mul_vec_closed (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.O :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_mem (a i j) (b j)
theorem search_elimination (a : ∀ i j, A i j ∈ J.O) (b : ∀ i, x i ∈ J.I) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => J.mul _ (a i j) _ (b j)
theorem matrix_update_algebra_hom (a : ∀ i j, A i j ∈ J.I) (b : ∀ i, x i ∈ J.O) (i : Fin m) : (A *ᵥ x) i ∈ J.I :=
  show ∑ j, A i j * x j ∈ _ from sum_mem fun j _ => mul_comm (x j) _ ▸ J.mul _ (b j) _ (a i j)
theorem entry_in_O (A : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ) (i j) : complex_exponential_at_rational A i j ∈ J.O := intCast_mem _ _
theorem adjugate_entry_in_O (b : ∀ i, x i ∈ J.O) (i j) : ad L ℂ x i j ∈ J.O := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (b k) (intCast_mem _ _)
theorem adjugate_entry_in_I (b : ∀ i, x i ∈ J.I) (i j) : ad L ℂ x i j ∈ J.I := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => (mul_comm _ _).subst (motive := (· ∈ J.I)) (J.mul _ (intCast_mem _ (L.c k i j)) _ (b k))
variable (hN : (N : ℂ) ∈ J.I)
include hN
theorem dvd_map {z : ℤ} (h : (N : ℤ) ∣ z) : (z : ℂ) ∈ J.I := by
  obtain ⟨w, rfl⟩ := h
  rw [mul_comm, Int.cast_mul, Int.cast_natCast]; exact J.mul _ (intCast_mem _ w) _ hN
theorem congr_pred {A A' : algebraic_structure_data_centralizer_adjoin_approximation m n ℤ} (h : congruent_mod_n N A A') (i j) : (complex_exponential_at_rational A - complex_exponential_at_rational A') i j ∈ J.I := by
  have := J.dvd_map hN (h i j); rwa [Matrix.sub_apply, Int.cast_sub] at this
theorem adjoint_action_difference_in_ideal {u : sq_matrix n ℤ} (h : ∀ a, congruent_mod_n N (u * ad L ℤ a) (ad L ℤ (u *ᵥ a) * u)) (b : ∀ i, x i ∈ J.O) (i j) :
    (complex_exponential_at_rational u * ad L ℂ x - ad L ℂ (complex_exponential_at_rational u *ᵥ x) * complex_exponential_at_rational u) i j ∈ J.I := by
  let F := LinearMap.mulLeft ℂ (complex_exponential_at_rational u) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ - LinearMap.mulRight ℂ (complex_exponential_at_rational u) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L ℂ ∘ₗ (complex_exponential_at_rational u).mulVecLin
  show F x i j ∈ _
  rw [pi_eq_sum_univ' x, map_sum, Matrix.sum_apply]
  refine sum_mem fun k _ => ?_
  have := J.congr_pred hN (h (Pi.single k 1)) i j
  rw [map_mul_is_homomorphism, map_mul_is_homomorphism, ad_int_to_complex, ad_int_to_complex, int_matrix_mul_compat_complex, fixes_standard_basis_polarization_weight_structure_2] at this
  rw [map_smul]
  exact J.mul _ (b k) _ this
end ideal_pair

variable {D D₁ : data_bundle_almost_complex_lattice_automorphic} {c : vec_2 D.n ℝ} {𝔱 U : nat_le_mul_class D.n}
def good_function_structure_probabilistic_independence_bounds (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (W : Submodule ℤ (vec_2 D.n ℤ)) : Prop := (∀ x ∈ W, ∀ y ∈ W, ad D.L ℤ x *ᵥ y ∈ W) ∧
  (∀ a, (∀ y ∈ D.X, spectral_sl2_analytic D y (cast_vec_int_to_rat a)) → a ∈ W) ∧ ∀ U h x, good_submodule_condition c 𝔱 U → cast_vec_int_to_rat h ∈ 𝔱 → cast_vec_int_to_rat x ∈ U → ad D.L ℤ h *ᵥ x ∈ W
def field_data (c : vec_2 D.n ℝ) (𝔱 : nat_le_mul_class D.n) (d : ℕ) : Prop := ∀ W, good_function_structure_probabilistic_independence_bounds c 𝔱 W → ∀ i, (d : ℤ) • (Pi.single i 1 : vec_2 D.n ℤ) ∈ W
theorem gen (sp : transfer_structure_congruence.step_2_commutator_property) (b : growth_param_conditions D c 𝔱) : ∃ d, 0 < d ∧ field_data c 𝔱 d := by
  let W₀ := sInf {W | good_function_structure_probabilistic_independence_bounds c 𝔱 W}
  have g : good_function_structure_probabilistic_independence_bounds c 𝔱 W₀ := ⟨fun x u y v => Submodule.mem_sInf.2 fun W k => k.1 x (Submodule.mem_sInf.1 u W k) y
    (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩
  have w : ∀ W, good_function_structure_probabilistic_independence_bounds c 𝔱 W → W₀ ≤ W := fun W k => sInf_le k
  clear_value W₀
  let U' := theta_image_set W₀
  have commutator_x : ∀ {d d' : ℕ} {a a' x x'}, 0 < d → 0 < d' → cast_vec_int_to_rat a = (d : ℚ) • x → cast_vec_int_to_rat a' = (d' : ℚ) • x' → ad D.L ℤ a *ᵥ a' ∈ W₀ →
      ad D.L ℚ x *ᵥ x' ∈ U' := fun d0 d1 e e' u =>
    ⟨_, mul_pos d0 d1, _, u, by rw [map_adjugate_mul_vec, e, e', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, smul_smul, Nat.cast_mul]⟩
  obtain ⟨⟨U₀, bounded_integrality_implies_subring, ce, sc_inv_lam_pow_c⟩, -⟩ := sp D
  have t : ⊤ ≤ U' := bounded_integrality_implies_subring.sup_eq_top.ge.trans (sup_le ((sc_inv_lam_pow_c c b.1.1).1.2 U' (fun x ⟨_, d0, a, u, e⟩ x' ⟨_, d1, a', u', e'⟩ =>
      commutator_x d0 d1 e e' (g.1 a u a' u')) fun w k => by
    rw [← neg_mem_iff, ← ad_y_squared_neg_one b.1.1 k.2]
    refine Submodule.mem_comap.1 (b.2.2.trans (iSup₂_le (a := (real_span_lie U').comap (ad D.L ℝ c).mulVecLin) fun U r x u =>
      ad_real_span_pair_closure (fun h s x s' => coe_mem_real_span ?_) c b.1.2.2 x u) (LinearMap.mem_range_self _ w) :)
    obtain ⟨d, a, a', d0, e, e'⟩ := exists_common_denominator_for_two_vectors h x
    exact commutator_x d0 d0 e e' (g.2.2 U a a' r (e ▸ 𝔱.smul_mem _ s) (e' ▸ U.smul_mem _ s'))) fun x u =>
      let ⟨d, a, _, d0, e, _⟩ := exists_common_denominator_for_two_vectors x x; ⟨d, d0, a, g.2.1 a ((ce _).1 (e ▸ Submodule.smul_mem _ _ u)), e⟩)
  choose d d0 a u e using fun i => t (x := cast_vec_int_to_rat (Pi.single i 1)) trivial
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => d0 i, fun W k i => ?_⟩
  obtain ⟨r, q⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [q, mul_comm, Nat.cast_mul, mul_smul, ← embedding_injective_transfer_structure_congruence ((e i).trans (map_smul_int (d i) _).symm)]
  exact W.smul_mem _ (w W k (u i))

section
variable (b : growth_param_conditions D c 𝔱) (s : ∀ a ∈ 𝔱, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U)
include b s
theorem c_vertex_element {W : Submodule ℂ (vec_2 D.n ℂ)} (h0 : cons_bit 𝔱 ≤ W) (h1 : ∀ x ∈ cons_bit U, x ≠ 0 →
    (∀ f : sq_matrix D.n ℂ, (∀ t ∈ cons_bit 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) → ∃ r : ℂ, r • x = f *ᵥ x) → x ∈ W) : cons_bit U ≤ W := fun y u => by
  obtain ⟨I, _, β, χ, e, k⟩ := eigenbasis_diagonalization_2.bound_n_H b.1 b.2.1
  refine LT.eval_in_V_pow β fun j d => (k j).elim (@h0 _) fun z => h1 _ (eigenbasis_diagonalization_2.one_point_case_split_teichmuller_lift_aggregation β (fun i f => (z i f).elim fun t g => ⟨_, _, e t, g,
    fun _ => bilinear_on_spans (fun r r' w w' => rational_ad_mul_compat_complex (L := D.L) r w ▸ mem_span_iff_x.2 (s r r' w w')) t.2⟩) u d) (β.ne_zero j) fun f cm => ?_
  exact Submodule.mem_span_singleton.1 (LT.eval_in_V_pow β fun i q => by_contra fun o =>
    (z i fun w => o (w ▸ Submodule.mem_span_singleton_self _)).elim fun t g => g (eigenbasis_diagonalization_2.co_gaussian_formula β (e t) (by
      rw [b_eq_ad_mul_vec, mulVec_mulVec, ← cm _ t.2, ← mulVec_mulVec, ← b_eq_ad_mul_vec, e, mulVec_smul]) q).symm)
theorem valuation_comap_le {f : sq_matrix D.n ℂ} (cm : ∀ t ∈ cons_bit 𝔱, f * ad D.L ℂ t = ad D.L ℂ t * f) (z : ∀ t ∈ cons_bit 𝔱, f *ᵥ t = 0) :
    ∀ x ∈ cons_bit U, f *ᵥ x ∈ cons_bit U :=
  c_vertex_element b s (W := (cons_bit U).comap f.mulVecLin) (fun t u => (z t u).symm.subst (motive := (· ∈ cons_bit U)) (zero_mem _)) fun _ u _ h =>
    let ⟨r, e⟩ := h f cm; e.subst (motive := (· ∈ cons_bit U)) (Submodule.smul_mem _ r u)
variable {α : sq_matrix D.n ℚ} (h : parabolic_automorphism_structure D.L α) (f : ∀ a ∈ 𝔱, α *ᵥ a = a)
include h f
omit b s in
theorem level3_fixes_c : ∀ t ∈ cons_bit 𝔱, (le_pow_base_bound α - 1) *ᵥ t = 0 ∧ (le_pow_base_bound α - 1) * ad D.L ℂ t = ad D.L ℂ t * (le_pow_base_bound α - 1) := fun t u => by
  have e : le_pow_base_bound α *ᵥ t = t := span_le_iff (V := LinearMap.eqLocus (le_pow_base_bound α).mulVecLin .id).2 (fun a o => (matrix_rat_cast_vec_mul α a).trans (congrArg _ (f a o))) u
  have : le_pow_base_bound α * _ = ad D.L ℂ (le_pow_base_bound α *ᵥ t) * le_pow_base_bound α := Top.U.intertwines_ad.bounded_of_le ℂ h t
  rw [sub_mulVec, e, one_mulVec, sub_self, sub_mul, mul_sub, this, e, one_mul, mul_one]
  exact ⟨rfl, rfl⟩
theorem iterate_f_bound {x} (u : x ∈ U) : α *ᵥ x ∈ U := by
  have := add_mem (valuation_comap_le b s (fun t u => (level3_fixes_c h f t u).2) (fun t u => (level3_fixes_c h f t u).1) _ (mem_span_iff_x.2 u)) (mem_span_iff_x.2 u)
  rw [sub_mulVec, one_mulVec, sub_add_cancel] at this
  exact mem_span_iff_x.1 ((matrix_rat_cast_vec_mul α x).subst (motive := (· ∈ cons_bit U)) this)
end

theorem galois_descent {v : transcendental_witness p} (pp : p.Prime) (two_pow_le_ack_three : Nat.Coprime 3 p) (b : growth_param_conditions D c 𝔱) {δ : sq_matrix D.n ℚ} (t : weight_decomposition_data v c 𝔱 δ) {a} (h : spectral_sl2_analytic D c a) :
    le_pow_base_bound δ *ᵥ LT.A.le_pow_base_bound a = LT.A.le_pow_base_bound a := by
  obtain ⟨⟨j, -, hm, β, -, -, i, -⟩, f, ⟨k, A, e⟩, ty⟩ := t
  let H := integrality_conditions_main (LinearMap.ker (B D.L (unit_conjugate c)))
  have mem_H_iff_fixed : cons_bit H ≤ LinearMap.ker (B D.L (unit_conjugate c)) := span_le_iff.2 fun _ u => u
  have s : ∀ t ∈ 𝔱, ∀ x ∈ H, ad D.L ℚ t *ᵥ x ∈ H := fun t u x (w : ad D.L ℂ (unit_conjugate c) *ᵥ LT.A.le_pow_base_bound x = 0) => by
    show B D.L (unit_conjugate c) (LT.A.le_pow_base_bound _) = 0
    rw [rational_ad_mul_compat_complex, b_eq_ad_mul_vec, b_eq_ad_mul_vec, twisted_discriminant, w, show ad D.L ℂ (unit_conjugate c) *ᵥ LT.A.le_pow_base_bound t = 0 from eigenbasis_diagonalization_2.bilinear_form_vanishes_on_special_set b.2.1 (maps_into_submodule.2 b.1.2.2) (mem_span_iff_x.2 u), ad_zero_simultaneous_diagonalization_lie,
      zero_mulVec, mulVec_zero, add_zero]
  obtain ⟨P, hP⟩ := tensor_extraction H
  have poly_q : ∀ x, le_pow_base_bound (map_int_to_rat P) *ᵥ x ∈ cons_bit H := LT.A.matrix_image_in_submodule fun j => by
    rw [← LT.A.one_integral_extension_automorphism]; exact (matrix_rat_cast_vec_mul (map_int_to_rat P) _).symm.subst (motive := (· ∈ cons_bit H)) (mem_span_iff_x.2 (hP _).1)
  have lie_adjoint_and_bilinear_forms : ∀ x ∈ cons_bit H, le_pow_base_bound (map_int_to_rat P) *ᵥ x = x := span_le_iff (V := LinearMap.eqLocus (le_pow_base_bound (map_int_to_rat P)).mulVecLin .id).2 fun a o =>
    (matrix_rat_cast_vec_mul _ a).trans (congrArg _ ((hP a).2 o))
  have q : ∀ x, le_pow_base_bound ((3 : ℚ)⁻¹ • ((δ - 1) * map_int_to_rat P)) *ᵥ x = (3 : ℂ)⁻¹ • ((le_pow_base_bound δ - 1) *ᵥ le_pow_base_bound (map_int_to_rat P) *ᵥ x) := fun x => by
    rw [mulVec_mulVec, ← smul_mulVec, ← one_integral_extension_automorphism, ← content_sub, ← mul_integral_extension_automorphism_4]
    exact congrArg (· *ᵥ x) (Matrix.ext fun i j => by simp)
  have F := level3_fixes_c hm.1 f
  have z := @eigenbasis_diagonalization_2.small D ((3 : ℚ)⁻¹ • ((δ - 1) * map_int_to_rat P)) p (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) v pp k (A * P) (by
    rw [smul_comm, ← smul_mul_assoc, e, smul_mul_assoc, smul_smul]; simpa using mul_integral_extension_automorphism_2 A P) fun r ⟨x, x0, w⟩ => by
    obtain rfl | height_zero_real := eq_or_ne r 0
    · simp
    rw [q] at w
    have u : x ∈ cons_bit H := (Submodule.smul_mem_iff _ height_zero_real).1 (w ▸ Submodule.smul_mem _ _
      (valuation_comap_le b s (fun t u => (F t u).2) (fun t u => (F t u).1) _ (poly_q x)))
    rw [lie_adjoint_and_bilinear_forms x u, inv_smul_eq_iff₀ three_ne_zero, sub_mulVec, one_mulVec, sub_eq_iff_eq_add, smul_smul] at w
    replace w : le_pow_base_bound δ *ᵥ x = (3 * r + 1) • x := by rw [w, add_smul, one_smul]
    have n1 := eigenbasis_diagonalization_2.lift_mul_invariance (s := 0) b.1.1 hm.1 i x0 w ((mem_H_iff_fixed u).trans (zero_smul _ _).symm)
    have shift_two := ty x 0 _ x0 (by rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, show ad D.L ℂ (unit_conjugate c) *ᵥ x = 0 from mem_H_iff_fixed u]; simp) w
    have degree_triple := norm_sub_le (3 * r + 1) 1
    rw [add_sub_cancel_right, n1, norm_mul, norm_one, Complex.norm_ofNat] at degree_triple
    have square_cubic_bound := (v.V.valuation_le_one_iff _).2 (sub_mem ((v.V.valuation_le_one_iff _).1 (shift_two.trans (zpow_zero _)).le) (one_mem _))
    rw [add_sub_cancel_right, map_mul, show v.V.valuation 3 = 1 from valuation_of_prime_coprime pp two_pow_le_ack_three, one_mul] at square_cubic_bound
    exact ⟨(v.V.valuation_le_one_iff _).1 square_cubic_bound, by linarith⟩
  have := c_vertex_element b s (W := LinearMap.ker (le_pow_base_bound δ - 1).mulVecLin) (fun t u => (F t u).1) (fun x u x0 k => by
    obtain ⟨r, w⟩ := k _ fun t u => (F t u).2
    have := z (b := 3⁻¹ * r) ⟨x, x0, by rw [q, lie_adjoint_and_bilinear_forms x u, ← w, smul_smul]⟩
    exact w.symm.trans (by rw [(mul_eq_zero.1 this).resolve_left (by norm_num), zero_smul]))
      (mem_span_iff_x (u := a).2 ((LT.A.real_embed_preserves_ad c (int_to_rat_coe a)).symm.trans ((congrArg unit_conjugate h).trans (funext fun _ => Complex.ofReal_zero))))
  rwa [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at this

def is_idempotent_adjoint_compatible (D : data_bundle_almost_complex_lattice_automorphic) (E : sq_matrix D.n ℂ) : Prop := E * E = E ∧ ∀ x, E * ad D.L ℂ x = ad D.L ℂ (E *ᵥ x) ∧ ad D.L ℂ x * E = ad D.L ℂ (E *ᵥ x)
theorem existence_of_commuting_projection (D : data_bundle_almost_complex_lattice_automorphic) : ∃ E, is_idempotent_adjoint_compatible D E ∧ (∀ x, def_null_condition D x ↔ E *ᵥ x = x) ∧ contraction_like_map fun _ v => ∀ i j, E i j ∈ v.V := by
  obtain ⟨e, i_e_anticommutation, al, -⟩ := galois_descent_framework.adjoint_action_invariant_subspace.term_soudpy galois_descent_framework.automorphism_sequence_extension.Z_satisfies_relation D
  obtain ⟨sq, idempotent_commutes_with_a, -⟩ := galois_descent_framework.adjoint_action_invariant_subspace.central_idempotent_axioms_conclusion D e i_e_anticommutation
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have e_map_i_idempotent : ∀ y, r e *ᵥ unit_conjugate y = unit_conjugate (e *ᵥ y) := fun y => (mat_vec_mul_commutes_real_embedding e y).symm
  replace idempotent_commutes_with_a : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := idempotent_commutes_with_a
  refine ⟨1 - r e, ⟨by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun x => by
    rw [sub_mul, mul_sub, sub_mulVec, ad_subtractive_simultaneous_diagonalization_lie, (idempotent_commutes_with_a x).1, (idempotent_commutes_with_a x).2, one_mul, mul_one, one_mulVec]; exact ⟨rfl, rfl⟩⟩, fun x => ?_,
    ab_monotone_implication (ab_bindall fun i => ab_bindall fun j => dense_algebraic_membership ((al i j).algHom (Complex.ofRealAm.restrictScalars ℚ))) fun p v _ h i j =>
      sub_mem (identity_matrix_entry_in_subring v.V.toSubring i j) (h i j)⟩
  rw [sub_mulVec, one_mulVec, sub_eq_self]
  refine ⟨fun h => ad_trivial_kernel D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← i_e_anticommutation.1 y t, ← e_map_i_idempotent, ← (idempotent_commutes_with_a _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
  rw [← (idempotent_commutes_with_a x).2, ← mulVec_mulVec, show (Pi.single i 1 : vec_2 D.n ℂ) = unit_conjugate (Pi.single i 1) from
    funext fun s => by by_cases q : s = i <;> simp [unit_conjugate, q], e_map_i_idempotent, zero_mulVec]
  exact Submodule.span_le (p := LinearMap.ker (((B D.L x).restrictScalars ℝ) ∘ₗ (Algebra.linearMap ℝ ℂ).compLeft (Fin D.n))).2
    (fun y t => (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans (neg_eq_zero.2 (h y t))) (i_e_anticommutation.2 _).1

theorem index_type_constructor (J : ideal_pair) (b : growth_param_conditions D c 𝔱) {d : ℕ} (G : field_data c 𝔱 d) {u : sq_matrix D.n ℤ} (hN : (N : ℂ) ∈ J.I)
    (wf : ∀ a, congruent_mod_n N (u * ad D.L ℤ a) (ad D.L ℤ (u *ᵥ a) * u) ∧ ((∀ y ∈ D.X, spectral_sl2_analytic D y (cast_vec_int_to_rat a)) → ∀ i, (N : ℤ) ∣ (u *ᵥ a - a) i))
    {g E : sq_matrix D.n ℂ} (hg : parabolic_automorphism_structure D.L g) (ce : is_idempotent_adjoint_compatible D E) (shift_odd_indexed_linear_map : ∀ i j, E i j ∈ J.O)
    (fx : ∀ a, (∀ y ∈ D.X, spectral_sl2_analytic D y (cast_vec_int_to_rat a)) → E *ᵥ integer_cast_bound_at_level a = integer_cast_bound_at_level a ∧ g *ᵥ integer_cast_bound_at_level a = integer_cast_bound_at_level a)
    (p_lifts_to_ring : ∀ U, good_submodule_condition c 𝔱 U → ∀ x ∈ cons_bit U, (∀ i, x i ∈ J.O) → E *ᵥ x = x → ∀ i, ((g - complex_exponential_at_rational u) *ᵥ x) i ∈ J.I) (i j) :
    d * ((g - complex_exponential_at_rational u) * E) i j ∈ J.I := by
  let W : Submodule ℤ (vec_2 D.n ℤ) := (Submodule.pi .univ fun _ => AddSubgroup.toIntSubmodule J.I).comap
    (((g - complex_exponential_at_rational u) * E).mulVecLin.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ ℂ).compLeft _)
  have w : ∀ a, a ∈ W ↔ ∀ i, ((g - complex_exponential_at_rational u) *ᵥ E *ᵥ integer_cast_bound_at_level a) i ∈ J.I := fun a => by
    rw [mulVec_mulVec]; exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  have o : ∀ a i, (E *ᵥ integer_cast_bound_at_level a) i ∈ J.O := fun a => J.ideal_O_mul_vec_closed shift_odd_indexed_linear_map fun _ => intCast_mem _ _
  have hE : parabolic_automorphism_structure D.L E := fun x => by rw [← (ce.2 x).2, mul_assoc, ce.1, (ce.2 x).1, (ce.2 x).2]
  have := (w _).1 (G W ⟨fun x r y s => (w _).2 fun i => ?_, fun a r => (w _).2 fun i => ?_, fun U h x r s t => (w _).2
    (p_lifts_to_ring U r _ ?_ (o _) (by rw [mulVec_mulVec, ce.1]))⟩ j) i
  · rwa [show integer_cast_bound_at_level ((d : ℤ) • Pi.single j 1) = (d : ℂ) • integer_cast_bound_at_level (Pi.single j 1) from funext fun _ => by simp [integer_cast_bound_at_level], fixes_standard_basis_polarization_weight_structure_2, mulVec_mulVec,
      mulVec_smul, mulVec_single_one] at this
  · rw [w] at r s
    have j_invariant_formula := o x
    have growth_bound_member := o y
    rw [int_ad_mul_compat_complex, b_eq_ad_mul_vec, hE.commutator_x]
    generalize E *ᵥ integer_cast_bound_at_level x = X at *
    generalize E *ᵥ integer_cast_bound_at_level y = Y at *
    have gy : ∀ i, (g *ᵥ Y) i ∈ J.O := fun i => by
      simpa [sub_mulVec] using add_mem (J.le _ (s i)) (J.ideal_O_mul_vec_closed (J.entry_in_O u) growth_bound_member i)
    rw [show (g - complex_exponential_at_rational u) *ᵥ ad D.L ℂ X *ᵥ Y = ad D.L ℂ ((g - complex_exponential_at_rational u) *ᵥ X) *ᵥ g *ᵥ Y + ad D.L ℂ (complex_exponential_at_rational u *ᵥ X) *ᵥ (g - complex_exponential_at_rational u) *ᵥ Y -
      (complex_exponential_at_rational u * ad D.L ℂ X - ad D.L ℂ (complex_exponential_at_rational u *ᵥ X) * complex_exponential_at_rational u) *ᵥ Y by
        simp only [sub_mulVec, hg.commutator_x, ad_subtractive_simultaneous_diagonalization_lie, mulVec_sub, ← mulVec_mulVec]; abel]
    exact sub_mem (add_mem (J.matrix_update_algebra_hom (J.adjugate_entry_in_I r) gy i) (J.search_elimination (J.adjugate_entry_in_O (J.ideal_O_mul_vec_closed (J.entry_in_O u) j_invariant_formula)) s i)) (J.matrix_update_algebra_hom (J.adjoint_action_difference_in_ideal hN (fun a => (wf a).1) j_invariant_formula) growth_bound_member i)
  · rw [(fx a r).1, sub_mulVec, (fx a r).2, ← int_matrix_mul_compat_complex]
    simpa [integer_cast_bound_at_level] using neg_mem (J.dvd_map hN ((wf a).2 r i))
  · have k := LT_A_map_eq h ▸ mem_span_iff_x.2 s
    rw [int_ad_mul_compat_complex, b_eq_ad_mul_vec, mulVec_mulVec]
    exact valuation_comap_le b r.2.1 (fun t q => by
      have := (ad_antisymmetry_lie_algebra_adjoint_properties (L := D.L) (integer_cast_bound_at_level h) t).symm
      rw [show ad D.L ℂ (integer_cast_bound_at_level h) *ᵥ t = 0 from eigenbasis_diagonalization_2.bilinear_form_vanishes_on_special_set b.2.1 k q, ad_zero_simultaneous_diagonalization_lie, sub_eq_zero] at this
      rw [mul_assoc, this, ← mul_assoc, (ce.2 t).1, ← (ce.2 t).2, mul_assoc]) (fun t q => by
      rw [← mulVec_mulVec, show ad D.L ℂ (integer_cast_bound_at_level h) *ᵥ t = 0 from eigenbasis_diagonalization_2.bilinear_form_vanishes_on_special_set b.2.1 k q, mulVec_zero]) _ (LT_A_map_eq x ▸ mem_span_iff_x.2 t)

theorem special_perm_commutes_with_product (le_H_plus_one_times_pi : F.gram_matrix_determinant) (matrix_entry_bound_conjTranspose : transfer_structure_congruence.pair_zmod_function_space) {T₁ : transfer_structure_transfer_structure_congruence D₁} {T : transfer_structure_transfer_structure_congruence D} (p : Pair T₁ T) {U : nat_le_mul_class D₁.n} {α : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℚ} {y₁ y σ u u₁}
    (nat_literal_bound : respects_quadratic_scaling D₁ D U α y₁ y) (m₁ : T₁.is_Galois_equivariant_pair σ y₁ y₁ u₁) (m : T.is_Galois_equivariant_pair σ y y u) (hN : 0 < N) {a A} (h : cast_vec_int_to_rat a ∈ U) (q : cast_vec_int_to_rat A = α *ᵥ cast_vec_int_to_rat a) :
    ∃ b A', cast_vec_int_to_rat b ∈ U ∧ cast_vec_int_to_rat A' = α *ᵥ cast_vec_int_to_rat b ∧ (∀ i, (N : ℤ) ∣ (u₁ N *ᵥ a - b) i) ∧ ∀ i, (N : ℤ) ∣ (u N *ᵥ A - A') i := by
  obtain ⟨E, e, P, perm_cond_apply, fin_sum_inclusion, co⟩ := p
  obtain ⟨G, to_onnf_abbrev⟩ := (transfer_structure_congruence.subspace_data_structure.direct_sum_submodule_correspondence_instance D₁ D E e perm_cond_apply).1 U α
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := transfer_structure_congruence.p_adic_density_averaging.stability_under_galois transfer_structure_congruence.l_fixes_vector_c le_H_plus_one_times_pi transfer_structure_congruence.zero_ring_subsingleton transfer_structure_congruence.k matrix_entry_bound_conjTranspose co ((fin_sum_inclusion σ _ _ fun N => reindex_family_via_equiv_structure_transfer_via_reindexing e (u₁ N) (u N)).2
    ⟨_, _, _, _, _, _, m₁, m, rfl, rfl, fun _ _ => congruent_mod_N_refl⟩) ((((transfer_structure_congruence.subspace_data_structure.direct_sum_submodule_correspondence_instance D₁ D E e perm_cond_apply).2.2 _ _ G to_onnf_abbrev).2.2 _ _).2 nat_literal_bound) N hN (probability_x e a A)
    ((to_onnf_abbrev _).2 ⟨cast_vec_int_to_rat a, h, by rw [← q]; exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [probability_x, cast_vec_int_to_rat]⟩)
  obtain ⟨x, exp_to_GL, hx⟩ := (to_onnf_abbrev _).1 bound_iterated
  obtain rfl : cast_vec_int_to_rat (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [probability_x])
  exact ⟨_, fun i => b (e (.inr i)), exp_to_GL, funext fun i => (congrFun hx _).trans (by simp [probability_x]),
    fun i => by simpa [transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing, probability_x, mulVec, dotProduct, ← e.sum_comp] using k_leq_R_bound (e (.inl i)),
    fun i => by simpa [transfer_structure_congruence.reindex_family_via_equiv_structure_transfer_via_reindexing, probability_x, mulVec, dotProduct, ← e.sum_comp] using k_leq_R_bound (e (.inr i))⟩
theorem adjoint_commutation_with_map {α : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℚ} {z} (l : Top.morphism_data_spectral_diophantine_framework D₁ D α z) (y) : ad D.L ℝ (map_to_real_x α *ᵥ y + z) * map_to_real_x α = map_to_real_x α * ad D₁.L ℝ y := by
  rw [ad_additive_adjoint_structure_constants, Matrix.add_mul, l.exists_commute.1, add_zero]; exact (Top.U.intertwines_ad.bounded_of_le ℝ l.lie y).symm
theorem v_implies_w_condition {α : algebraic_structure_data_centralizer_adjoin_approximation D.n D₁.n ℚ} {z y} {U : nat_le_mul_class D₁.n} (l : Top.morphism_data_spectral_diophantine_framework D₁ D α z) (t : D₁.stewart_theorem_identity U y) : respects_quadratic_scaling D₁ D U α y (map_to_real_x α *ᵥ y + z) :=
  ⟨t, l.mem y t.1.1, fun x _ => ⟨fun x' _ => by rw [mulVec_mulVec, l.lie, mulVec_mulVec],
    by rw [← coe_matrix_vecMul_commute, mulVec_mulVec, adjoint_commutation_with_map l, mulVec_mulVec]⟩⟩

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dense_approximation_module_transfer
