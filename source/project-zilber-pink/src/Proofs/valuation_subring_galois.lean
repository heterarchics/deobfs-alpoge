import Proofs.valuation_ring_lift
import Proofs.integral_extension_automorphism_2
import Proofs.distinguished_set_properties
import Proofs.congruence_subgroup_action
import Proofs.special_element_closure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli)
open transfer_structure_congruence (congruent_mod_N_iff_map_zmod congruent_mod_N_refl relation_M_symmetric relation_M_transitive approx_cong_mul approx_cong_of_dvd transfer_from_class zero_ring_subsingleton)
open transfer_structure_congruence.p_adic_density_averaging (normalize_proportional)
open filtration_structure_module_map_teichmuller_2.K (iff_integral_extension_automorphism right_inv_2 left_inv_2 inv_integral_extension_automorphism mem_set_iff_norm_and_coprime set_antitone_in_M conjugate_membership)
variable {D : data_bundle_almost_complex_lattice_automorphic} {n d M N Q p j : ℕ} {α β β' : sq_matrix D.n ℚ} {γ δ : gl_int D.n} {y y' : vec_2 D.n ℝ} {V : ValuationSubring ℂ} {v : transcendental_witness p}

section
variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem predicate_implication_power_series_valuation_galois (h : holds_for_all_large_primes_def P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) : holds_for_all_large_primes_def Q :=
  h.imp fun _ a => ⟨a.1, fun p b c V d => k p V b d (a.2 p b c V d)⟩
theorem universal_implies_predicate (k : ∀ p V, P p V) : holds_for_all_large_primes_def P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem predicate_conjunction_power_series_valuation_galois (h : holds_for_all_large_primes_def P) (k : holds_for_all_large_primes_def Q) : holds_for_all_large_primes_def fun p V => P p V ∧ Q p V :=
  let ⟨M, a, b⟩ := h; let ⟨N, c, d⟩ := k
  ⟨M * N, Nat.mul_pos a c, fun p i j V l => ⟨b p i (mt (·.mul_right N) j) V l, d p i (mt (·.mul_left M) j) V l⟩⟩
theorem finite_intersection_preserves_property {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, holds_for_all_large_primes_def (P i)) : holds_for_all_large_primes_def fun p V => ∀ i, P i p V := by
  haveI := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p c d V l i =>
    b i p c (mt (·.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i))) d) V l⟩
end
theorem lift_mul_invariance (l : V.valuation p < 1) (c : d.Coprime p) : V.valuation d = 1 := by
  refine ((V.valuation_le_one_iff _).2 (natCast_mem V d)).eq_of_not_lt fun k => ?_
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 c
  have i : ∀ (a : ℤ) (x : ℂ), V.valuation x < 1 → V.valuation (a * x) < 1 := fun a x h => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (intCast_mem V a))).trans_lt h
  have := V.valuation.map_add_lt (i a _ k) (i b _ l)
  rw [show (a * d + b * p : ℂ) = 1 by exact_mod_cast e, map_one] at this
  exact lt_irrefl _ this
theorem eval_in_V_pow {u x : ℂ} (h : V.valuation u = 1) (a : u * x ∈ V) : x ∈ V := by
  rwa [← V.valuation_le_one_iff, map_mul, h, one_mul, V.valuation_le_one_iff] at a
theorem ab_coprime_n (h : 0 < d) : holds_for_all_large_primes_def fun p _ => d.Coprime p := ⟨d, h, fun _ a b _ _ => (a.coprime_iff_not_dvd.2 b).symm⟩
theorem ab_membership_in_valuations {c : ℂ} (h : IsAlgebraic ℚ c) : holds_for_all_large_primes_def fun _ V => c ∈ V := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  refine predicate_implication_power_series_valuation_galois (ab_coprime_n (Int.natAbs_pos.2 d0)) fun p V _ l a => eval_in_V_pow (lift_mul_invariance l a) ?_
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i.smul d.sign).tower_top (A := V))
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, zsmul_eq_mul, Int.cast_natCast] at e
  exact e ▸ w.2
theorem unit_in_set_implies_coprime (h : γ ∈ D.tag_of M) : congruent_mod_n M γ.1 1 := (mem_set_iff_norm_and_coprime.1 h).2
theorem coprime_with_N_implies_in_set (h : γ ∈ D.tag_of N) (c : congruent_mod_n M γ.1 1) : γ ∈ D.tag_of M := mem_set_iff_norm_and_coprime.2 ⟨(mem_set_iff_norm_and_coprime.1 h).1, c⟩
theorem unit_power_preserves_coprime {n : ℕ} {A : sq_matrix n ℤ} (c : congruent_mod_n M A 1) (e : ℕ) : congruent_mod_n M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact congruent_mod_N_refl
  | succ e a => simpa [pow_succ] using approx_cong_mul a c
theorem set_closed_under_mul_representation_galois_scaled_hom {n : ℕ} (a : M ∈ admissible_moduli n p) (b : N ∈ admissible_moduli n p) : M * N ∈ admissible_moduli n p :=
  ⟨Nat.mul_pos a.1 b.1, fun l h d => (h.dvd_mul.1 d).elim (a.2 l h) (b.2 l h)⟩
theorem set_closed_under_pow {n : ℕ} (a : M ∈ admissible_moduli n p) (j : ℕ) : M ^ j ∈ admissible_moduli n p := ⟨pow_pos a.1 j, fun l h d => a.2 l h (h.dvd_of_dvd_pow d)⟩
theorem constant_positive_in_set (n : ℕ) (h : 0 < Q) : holds_for_all_large_primes_def fun p _ => Q ∈ admissible_moduli n p :=
  ⟨∏ l ∈ Q.primeFactors, l * Nat.card (GL (Fin n) (ZMod l)), Finset.prod_pos fun l m =>
    haveI := Fact.mk (Nat.prime_of_mem_primeFactors m); Nat.mul_pos (NeZero.pos l) Nat.card_pos,
    fun _ _ k _ _ => ⟨h, fun l a b c => k (c.trans (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.2 ⟨a, b, h.ne'⟩)))⟩⟩
theorem prime_exponent_existence {n : ℕ} (hp : p.Prime) (a : M ∈ admissible_moduli n p) {A B : sq_matrix n ℤ} (c : congruent_mod_n M (A * B) 1) : ∃ e, ¬ p ∣ e ∧ congruent_mod_n M (A ^ e) 1 := by
  induction M using induction_on_primes with
  | zero => exact absurd a.1 (lt_irrefl 0)
  | one => exact ⟨1, hp.not_dvd_one, fun _ _ => one_dvd _⟩
  | prime_mul l M lp ih =>
    obtain ⟨e, e1, e2⟩ := ih ⟨Nat.pos_of_mul_pos_left a.1, fun q h d => a.2 q h (d.mul_left l)⟩ (approx_cong_of_dvd (Dvd.intro_left _ rfl) c)
    have c' := congruent_mod_N_iff_map_zmod.1 (approx_cong_of_dvd (Dvd.intro _ rfl) c)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at c'
    have g_inverse_lipschitz : congruent_mod_n l (A ^ Nat.card (GL (Fin n) (ZMod l))) 1 := congruent_mod_N_iff_map_zmod.2 ((map_pow (Int.castRingHom (ZMod l)).mapMatrix A _).trans
      ((congrArg Units.val (pow_card_eq_one' (x := Units.mkOfMulEqOne _ _ c'))).trans (map_one (Int.castRingHom (ZMod l)).mapMatrix).symm))
    by_cases q : l ∣ M
    · refine ⟨e * l, fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_right _), fun i j => ?_⟩
      rw [pow_mul, ← mul_geom_sum, mul_comm l, Nat.cast_mul, mul_apply]
      refine Finset.dvd_sum fun k _ => mul_dvd_mul (e2 i k) ?_
      simpa [Matrix.sum_apply] using dvd_add (Finset.dvd_sum fun t (_ : t ∈ Finset.range l) => unit_power_preserves_coprime (approx_cong_of_dvd q e2) t k j)
        (dvd_mul_right (l : ℤ) ((1 : sq_matrix n ℤ) k j))
    · refine ⟨e * Nat.card (GL (Fin n) (ZMod l)), fun d => (hp.dvd_mul.1 d).elim e1 fun d => a.2 l lp (Dvd.intro _ rfl) (d.mul_left _),
        fun i j => ?_⟩
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.2 (lp.coprime_iff_not_dvd.2 q)).mul_dvd (by rw [pow_mul']; exact unit_power_preserves_coprime g_inverse_lipschitz e i j)
        (by rw [pow_mul]; exact unit_power_preserves_coprime e2 _ i j)
section
variable {C : D.galois_descent_data_approximation_admissibility} {σ : ℂ ≃+* ℂ} {u u' : ℕ → sq_matrix D.n ℤ}
theorem scaling_preserves_relation_representation_galois_scaled_hom (m : C.is_Galois_equivariant_pair σ y y' u) (h : γ ∈ D.tag_of 3) : C.is_Galois_equivariant_pair σ y (multiplicative_action_instance γ y') fun N => γ.1 * u N := ((zero_ring_subsingleton D (transfer_from_class C) σ y y' u m).2.2.1 γ h).1
theorem two_relations_factor {z : vec_2 D.n ℝ} (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C.is_Galois_equivariant_pair σ y z u') :
    ∃ β ∈ D.tag_of 3, z = multiplicative_action_instance β y' ∧ ∀ N, 0 < N → congruent_mod_n N (u' N) (β.1 * u N) := by
  simpa using (zero_ring_subsingleton D (transfer_from_class C) σ y y' u m).2.1 1 (one_mem _) z u' ((bounded_lattice_approximation.gl_rep_one y).symm ▸ m')
theorem theta_ratio_preserved_under_sigma (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : C.is_Galois_equivariant_pair σ y y' u) (c : congruent_mod_n M (u M) 1) (i j) :
    σ (C.θ M y i / C.θ M y j) = C.θ M y' i / C.θ M y' j :=
  (map_div₀ σ _ _).trans (normalize_proportional ((C.ex M σ p d z).2 _ _ _ m c).2.2 i j).symm
theorem exists_compatible_pair_with_theta_invariance (p : 0 < M) (d : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (h : y ∈ D.X)
    (f : ∀ i j, σ (C.θ M y i / C.θ M y j) = C.θ M y i / C.θ M y j) : ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n M (u M) 1 := by
  obtain ⟨y', u, m, c⟩ := (C.ex M σ p d z).1 y h
  have h' := (C.wf _ _ _ _ m).2.1
  obtain ⟨j, n⟩ := Function.ne_iff.1 ((C.base M p d).1.model.ne y h)
  have e := fun i => (f i j).symm.trans (theta_ratio_preserved_under_sigma p d z m c i j)
  have n' : C.θ M y' j ≠ 0 := fun q => by simpa [q, show C.θ M y j ≠ 0 from n] using e j
  obtain ⟨γ, a, b⟩ := ((C.base M p d).1.sep y' h' y h).1 ⟨_, div_ne_zero n n', funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← e, div_mul_cancel₀ _ n]⟩
  exact ⟨_, by simpa only [← b] using scaling_preserves_relation_representation_galois_scaled_hom m (set_antitone_in_M d a), by simpa using approx_cong_mul (unit_in_set_implies_coprime a) c⟩
end
theorem level3_fixes_c (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (c2 : F.main_rank_bound) : galois_symmetry := fun D C c M cm p d => by
  let S : Set ℂ := {C.ζ 3, C.ζ M} ∪ .range fun q : _ × _ => C.θ M c q.1 / C.θ M c q.2
  have := ((Set.toFinite _).union (Set.finite_range _) : S.Finite).to_subtype
  refine ⟨.adjoin ℚ S, IntermediateField.finiteDimensional_adjoin ?_, fun σ h => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨q, rfl⟩)
    exacts [(C.base 3 three_pos dvd_rfl).2.isIntegral, (C.base M p d).2.isIntegral,
      (mem_algebraicClosure_iff.1 (transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result C p d cm _ _)).isIntegral]
  replace h := fun a m => h a (IntermediateField.subset_adjoin ℚ S m)
  obtain ⟨u, m, k⟩ := exists_compatible_pair_with_theta_invariance p d (h _ (.inl (.inr rfl))) cm.1 fun i j => h _ (.inr ⟨(i, j), rfl⟩)
  refine ⟨h _ (.inl (.inl rfl)), ⟨u, m⟩, fun u' m' => relation_M_transitive ?_ k⟩
  obtain ⟨β, a, b, e⟩ := two_relations_factor m m'
  simpa [galois_descent_framework.special_element_closure_congruence.of_card_le_r c2 a cm.1 b.symm] using e M p

def p_adic_valuation_bound_spectral_decomposition_core (V : ValuationSubring ℂ) (r : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ w ∈ V, z = r * w}
  add_mem' := by rintro _ _ ⟨a, h, rfl⟩ ⟨b, k, rfl⟩; exact ⟨_, add_mem h k, (mul_add _ _ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (mul_zero _).symm⟩
  neg_mem' := by rintro _ ⟨a, h, rfl⟩; exact ⟨_, neg_mem h, (mul_neg _ _).symm⟩
abbrev to_rat_alg_hom : sq_matrix n ℚ →+* sq_matrix n ℂ := (Rat.castHom ℂ).mapMatrix
abbrev int_to_rat_matrix_ring_hom : sq_matrix n ℤ →+* sq_matrix n ℚ := (Int.castRingHom ℚ).mapMatrix
def parameterized_level_map : gl_int n →* sq_matrix n ℚ := (int_to_rat_matrix_ring_hom (n := n)).toMonoidHom.comp (Units.coeHom _)
section
variable {r a z : ℂ} {A : sq_matrix n ℂ} {x : vec_2 n ℂ}
theorem frechet_deriv_mul (h : a ∈ V) (k : z ∈ p_adic_valuation_bound_spectral_decomposition_core V r) : a * z ∈ p_adic_valuation_bound_spectral_decomposition_core V r := let ⟨_, b, e⟩ := k; ⟨_, mul_mem h b, by rw [e, mul_left_comm]⟩
theorem matrix_vec_mul_preserves_scaled_module (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ p_adic_valuation_bound_spectral_decomposition_core V r) (i) : (A *ᵥ x) i ∈ p_adic_valuation_bound_spectral_decomposition_core V r :=
  sum_mem (t := .univ) fun j _ => frechet_deriv_mul (h i j) (k j)
theorem matrix_vec_mul_V_entries_scaled_module (h : ∀ i k, A i k ∈ p_adic_valuation_bound_spectral_decomposition_core V r) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ p_adic_valuation_bound_spectral_decomposition_core V r :=
  sum_mem (t := .univ) (f := fun j => A i j * x j) fun j _ => mul_comm (x j) _ ▸ frechet_deriv_mul (k j) (h i j)
theorem matrix_vec_mul_preserves_V (h : ∀ i k, A i k ∈ V) (k : ∀ i, x i ∈ V) (i) : (A *ᵥ x) i ∈ V :=
  sum_mem (t := .univ) fun j _ => mul_mem (h i j) (k j)
theorem int_matrix_cast_to_complex_in_V (A : sq_matrix n ℤ) (i k) : to_rat_alg_hom (int_to_rat_matrix_ring_hom A) i k ∈ V := by simp
theorem congruent_iff_valuation_diff {A B : sq_matrix n ℤ} (c : congruent_mod_n N A B) (i k) : (to_rat_alg_hom (int_to_rat_matrix_ring_hom A) - to_rat_alg_hom (int_to_rat_matrix_ring_hom B)) i k ∈ p_adic_valuation_bound_spectral_decomposition_core V N :=
  let ⟨w, e⟩ := c i k; ⟨w, intCast_mem V w, by simpa using congrArg (Int.cast : ℤ → ℂ) e⟩
theorem hom_of_inverse_matrix {G : Type} [Group G] (f : G →* sq_matrix n ℚ) (g : G) : f g⁻¹ = (f g)⁻¹ :=
  (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
theorem option_elim_nat (α : sq_matrix n ℚ) (x : vec_2 n ℚ) : unit_conjugate (int_to_rat_coe (α *ᵥ x)) = to_rat_alg_hom α *ᵥ unit_conjugate (int_to_rat_coe x) := funext fun i => by simp [unit_conjugate, int_to_rat_coe, mulVec, dotProduct]
end
def power_bound_property (D : data_bundle_almost_complex_lattice_automorphic) (x : vec_2 D.n ℂ) : Prop := ∀ y ∈ D.X, D.embed_right_real y *ᵥ x = 0
def matrix_preserves_V_on_solutions (V : ValuationSubring ℂ) (β : sq_matrix D.n ℚ) : Prop := ∀ x, (∀ i, x i ∈ V) → power_bound_property D x → ∀ i, (to_rat_alg_hom β *ᵥ x) i ∈ V
variable {x : vec_2 D.n ℂ}
theorem mask_eq_zero_iff : bounded_prime_predicate v D j α β ↔ ∀ x, (∀ i, x i ∈ v.V) → power_bound_property D x → ∀ i, (to_rat_alg_hom α *ᵥ x - to_rat_alg_hom β *ᵥ x) i ∈ p_adic_valuation_bound_spectral_decomposition_core v.V (p ^ j : ℕ) := by
  simp only [← sub_mulVec, ← map_sub, Nat.cast_pow]; rfl
theorem equiv_congruence_to_identity_mod_p_j : bounded_prime_predicate v D j α 1 ↔ ∀ x, (∀ i, x i ∈ v.V) → power_bound_property D x → ∀ i, (to_rat_alg_hom α *ᵥ x - x) i ∈ p_adic_valuation_bound_spectral_decomposition_core v.V (p ^ j : ℕ) := by
  simp only [mask_eq_zero_iff, map_one, one_mulVec]
theorem congruent_int_matrices_satisfy_relation {A B : sq_matrix D.n ℤ} (c : congruent_mod_n (p ^ j) A B) : bounded_prime_predicate v D j (int_to_rat_matrix_ring_hom A) (int_to_rat_matrix_ring_hom B) :=
  mask_eq_zero_iff.2 fun x a _ => sub_mulVec (to_rat_alg_hom (int_to_rat_matrix_ring_hom A)) _ x ▸ matrix_vec_mul_V_entries_scaled_module (congruent_iff_valuation_diff c) a
theorem of_real_implies_complex (h : L.parabolic_automorphism_structure D.L α) : L.parabolic_automorphism_structure D.L (to_rat_alg_hom α) := fun y => by
  have e : ∀ x, to_rat_alg_hom (ad D.L ℚ x) = ad D.L ℂ (unit_conjugate (int_to_rat_coe x)) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply, unit_conjugate, int_to_rat_coe]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.ad_finset_sum, L.ad_finset_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg to_rat_alg_hom (h (Pi.single i 1))
  rw [map_mul, map_mul, e, e, option_elim_nat, show unit_conjugate (int_to_rat_coe (Pi.single i 1)) = Pi.single i 1 from funext fun k => by
    by_cases c : k = i <;> simp [unit_conjugate, int_to_rat_coe, c]] at this
  rw [mulVec_smul, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm, smul_mul_assoc, this]
theorem scalar_mul_inverse_action (h : α * β = 1) (x : vec_2 D.n ℂ) : to_rat_alg_hom α *ᵥ to_rat_alg_hom β *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, h, map_one, one_mulVec]
theorem scalar_matrix_preserves_lattice (h : multiplier_structure D D d α) (c : power_bound_property D x) : power_bound_property D (to_rat_alg_hom α *ᵥ x) := fun y u => by
  have t : to_rat_alg_hom α⁻¹ *ᵥ unit_conjugate y = unit_conjugate (transpose_2 α⁻¹ y) := funext fun i => by simp [transpose_2, unit_conjugate, mulVec, dotProduct]
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← scalar_mul_inverse_action (right_inv_2 h) (unit_conjugate y), ← (of_real_implies_complex h.2.1.1).commutator_x, t]
  exact (congrArg _ (c _ ((inv_integral_extension_automorphism h).2.1.2 y u))).trans (mulVec_zero _)
theorem lattice_membership_iff_pointwise {a : vec_2 D.n ℚ} : power_bound_property D (unit_conjugate (int_to_rat_coe a)) ↔ ∀ y ∈ D.X, transfer_structure_congruence.spectral_sl2_analytic D y a := forall₂_congr fun y _ => by
  rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real, ← L.mat_vec_mul_commutes_real_embedding, transfer_structure_congruence.spectral_sl2_analytic, funext_iff, funext_iff]; simp [unit_conjugate]
theorem congruence_element_maps_to_scalar (h : γ ∈ D.tag_of M) : multiplier_structure D D 1 (parameterized_level_map γ) := filtration_structure_module_map_teichmuller_2.K.unit_for h
theorem coprime_scalar_in_v (h : multiplier_structure D D d α) (c : d.Coprime p) : matrix_preserves_V_on_solutions v.V α := fun _ a _ => matrix_vec_mul_preserves_V (fun i k => eval_in_V_pow (lift_mul_invariance v.lt c) (by
  obtain ⟨A, e⟩ := (iff_integral_extension_automorphism.1 h).2.2.2.2.1
  have := int_matrix_cast_to_complex_in_V (V := v.V) A i k
  rw [show int_to_rat_matrix_ring_hom A = _ from e] at this
  simpa using this)) a
theorem conjugation_preserves_congruence_filtration_conjugation_approximation (p0 : p ≠ 0) (h : multiplier_structure D D d β) (k : matrix_preserves_V_on_solutions v.V β) (k' : matrix_preserves_V_on_solutions v.V β⁻¹) (a : multiplier_structure D D N α) (o : bounded_prime_predicate v D j α 1) :
    bounded_prime_predicate v D j (β⁻¹ * α * β) 1 := equiv_congruence_to_identity_mod_p_j.2 fun x m c i => by
  choose w hw e using equiv_congruence_to_identity_mod_p_j.1 o _ (k x m c) (scalar_matrix_preserves_lattice h c)
  replace e : to_rat_alg_hom α *ᵥ to_rat_alg_hom β *ᵥ x - to_rat_alg_hom β *ᵥ x = ((p ^ j : ℕ) : ℂ) • w := funext e
  refine ⟨_, k' w hw (fun y u => (smul_eq_zero.1 ?_).resolve_left ((Nat.cast_ne_zero (R := ℂ)).2 (pow_ne_zero j p0))) i,
    congrFun (g := ((p ^ j : ℕ) : ℂ) • to_rat_alg_hom β⁻¹ *ᵥ w) ?_ i⟩
  · rw [← mulVec_smul, ← e, mulVec_sub, scalar_matrix_preserves_lattice a (scalar_matrix_preserves_lattice h c) y u, scalar_matrix_preserves_lattice h c y u, sub_zero]
  · rw [← mulVec_smul, ← e, mulVec_sub, scalar_mul_inverse_action (left_inv_2 h), map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec]
def congruence_subgroup_def (v : transcendental_witness p) (D : data_bundle_almost_complex_lattice_automorphic) (M j : ℕ) : Subgroup (gl_int D.n) where
  carrier := tower_10_pow_100 v D M j
  mul_mem' {γ δ} a b := ⟨mul_mem a.1 b.1, equiv_congruence_to_identity_mod_p_j.2 fun x m c i => by
    have := add_mem (matrix_vec_mul_preserves_scaled_module (int_matrix_cast_to_complex_in_V γ.1) (equiv_congruence_to_identity_mod_p_j.1 b.2 x m c) i) (equiv_congruence_to_identity_mod_p_j.1 a.2 x m c i)
    rw [mulVec_sub, mulVec_mulVec, ← map_mul] at this
    exact (congrArg (· ∈ _) ((sub_add_sub_cancel _ _ _).trans (congrArg (fun t => (to_rat_alg_hom t *ᵥ x - x) i) (parameterized_level_map.map_mul γ δ).symm))).mp this⟩
  one_mem' := ⟨one_mem _, (map_one int_to_rat_matrix_ring_hom) ▸ congruent_int_matrices_satisfy_relation congruent_mod_N_refl⟩
  inv_mem' {γ} a := ⟨inv_mem a.1, equiv_congruence_to_identity_mod_p_j.2 fun x m c i => by
    have := neg_mem (matrix_vec_mul_preserves_scaled_module (int_matrix_cast_to_complex_in_V γ⁻¹.1) (equiv_congruence_to_identity_mod_p_j.1 a.2 x m c) i)
    rwa [mulVec_sub, scalar_mul_inverse_action (α := int_to_rat_matrix_ring_hom γ⁻¹.1) (β := map_int_to_rat γ.1) (L.gl_int_to_matrix_R_inv γ).2, Pi.sub_apply, neg_sub] at this⟩
theorem congruence_subset (h : γ ∈ D.tag_of (M * p ^ j)) : γ ∈ tower_10_pow_100 v D M j :=
  ⟨set_antitone_in_M (Dvd.intro _ rfl) h, (map_one int_to_rat_matrix_ring_hom) ▸ congruent_int_matrices_satisfy_relation (approx_cong_of_dvd (Dvd.intro_left _ rfl) (unit_in_set_implies_coprime h))⟩
theorem conjugate_lift_congruence (p0 : p ≠ 0) (h : multiplier_structure D D d α) (c : d.Coprime p) (u : δ ∈ tower_10_pow_100 v D (M * d ^ 2) j) :
    ∃ γ ∈ tower_10_pow_100 v D M j, α⁻¹ * parameterized_level_map δ * α = parameterized_level_map γ :=
  let ⟨γ, a, e⟩ := conjugate_membership h u.1
  ⟨γ, ⟨a, (show map_int_to_rat γ.1 = α⁻¹ * parameterized_level_map δ * α from e) ▸ conjugation_preserves_congruence_filtration_conjugation_approximation p0 h (coprime_scalar_in_v h c) (coprime_scalar_in_v (inv_integral_extension_automorphism h) c) (congruence_element_maps_to_scalar u.1) u.2⟩, e.symm⟩

variable {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {C : D.galois_descent_data_approximation_admissibility} {g : T.G} {A : Subgroup T.G} {f : T.R}
def polynomial_nat_bounded_by_power (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (S : Subgroup (gl_int D.n)) : Subgroup T.G where
  carrier := {g | ∃ γ ∈ S, o.mat g = parameterized_level_map γ}
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, by rw [map_mul, map_mul, b, d]⟩
  one_mem' := ⟨1, one_mem _, by rw [map_one, map_one]⟩
  inv_mem' := fun ⟨_, a, b⟩ => ⟨_, inv_mem a, by rw [hom_of_inverse_matrix, hom_of_inverse_matrix, b]⟩
theorem indicator_nnreal_module_map_teichmuller (is : Is o 1 C M m) : g ∈ m.Γ ↔ ∃ γ ∈ D.tag_of M, o.mat g = parameterized_level_map γ := by
  rw [is.tag_of g]; simp only [Matrix.one_mul, Matrix.mul_one]; rfl
theorem injective_filtration_conjugation_approximation : Function.Injective (parameterized_level_map : gl_int n → _) := fun _ _ e => Units.ext (filtration_structure_module_map_teichmuller_2.K.norm_injective e)
theorem surjectivity_onto_congruence (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (h : γ ∈ D.tag_of M) : ∃ g, o.mat g = parameterized_level_map γ := (o.inj.2 _).2 ⟨1, congruence_element_maps_to_scalar h⟩
theorem membership_equiv_congruence_level (l : subgroup_from_gamma_mat v o M j A) (e : o.mat g = parameterized_level_map γ) : g ∈ A ↔ γ ∈ tower_10_pow_100 v D M j :=
  (l g).trans ⟨fun ⟨_, a, b⟩ => injective_filtration_conjugation_approximation (e.symm.trans b) ▸ a, fun a => ⟨γ, a, e⟩⟩
theorem action_compatibility_filtration_conjugation_approximation (e : o.mat g = parameterized_level_map γ) (x : T.X) : o.pr (g • x) = multiplicative_action_instance γ (o.pr x) := by rw [o.eqv, e]; exact filtration_structure_module_map_teichmuller_2.K.hom_group_action_equiv γ _
theorem z_in_gamma_invariant (m : T.main_structure_graded_algebra_evaluation_complex) (i : m.κ) : m.z i ∈ T.span_implies m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem rho_mul_graded_algebra_evaluation_complex (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem inst_mem_setOf (op : A ∈ T.Op) (le : A ≤ m.Γ) (h : ∀ f ∈ T.span_implies A, T.ρ g f = f) (x : T.X) : ∃ a ∈ A, g • x = a • x :=
  m.sep A op le x _ fun f r => (congrArg (T.ev (g • x)) (h f r).symm).trans (T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x)
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.combined_bound_conditions
