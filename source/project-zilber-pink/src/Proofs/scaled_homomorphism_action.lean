import Proofs.valuation_transfer_lift
import Proofs.int_rat_matrix_embedding
import Proofs.distinguished_set_properties
import Proofs.algebra_pairing_rational_transfer
import Proofs.congruence_subgroup_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.transfer_structure_congruence hiding k
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli)
open almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging (normalize_proportional)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {β : algebraic_structure_data_centralizer_adjoin_approximation D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : vec_2 D.n ℝ} {γ : gl_int D.n}

theorem hom_composition_action (β : algebraic_structure_data_centralizer_adjoin_approximation E.n D'.n ℚ) (α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ) (y : vec_2 D.n ℝ) : transpose_2 (β * α) y = transpose_2 β (transpose_2 α y) :=
  (congrArg (· *ᵥ y) (rat_det_mul β α)).trans (mulVec_mulVec _ _ _).symm
theorem hom_identity_action (y : vec_2 D.n ℝ) : transpose_2 (D' := D) 1 y = y := (congrArg (· *ᵥ y) coe_matrix_one).trans (one_mulVec y)
theorem hom_group_action_equiv (γ : gl_int D.n) (y : vec_2 D.n ℝ) : transpose_2 (D' := D) (map_int_to_rat γ.1) y = multiplicative_action_instance γ y := congrFun (bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding γ) y
theorem hom_compose {β : algebraic_structure_data_centralizer_adjoin_approximation E.n D'.n ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨height_mul_le_add_height_log_max_one_inequalities h.1 h'.1, fun y m => (hom_composition_action β α y).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem integer_matrix_iff_scalar_multiple {m n : ℕ} {A : algebraic_structure_data_centralizer_adjoin_approximation m n ℚ} : (∀ i j, (d * A i j).den = 1) ↔ ∃ B, map_int_to_rat B = (d : ℚ) • A :=
  ⟨fun h => ⟨of fun i j => (d * A i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨B, e⟩ i j => by rw [show d * A i j = B i j from (congrFun₂ e i j).symm, Rat.den_intCast]⟩
theorem den_divisibility {x : ℚ} (h : (d * x).den = 1) (c : d ∣ N) : (N * x).den = 1 := by
  obtain ⟨c, rfl⟩ := c
  rw [Nat.cast_mul, mul_right_comm, ← Rat.coe_int_num_of_den_eq_one h, ← Int.cast_natCast c, ← Int.cast_mul, Rat.den_intCast]
theorem scaled_hom_denominator_monotone (h : multiplier_structure D D' d α) (p : 0 < N) (c : d ∣ N) : multiplier_structure D D' N α :=
  ⟨p, h.2.1, h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨a, b, e, fun i j => ⟨den_divisibility (f i j).1 c, den_divisibility (f i j).2 c⟩⟩⟩
theorem inverse_pair_gives_scaled_hom (h : D.Hom D' α) (h' : D'.Hom D β) (a : β * α = 1) (b : α * β = 1) : ∃ d, multiplier_structure D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := exists_common_denominator_for_two_matrices α βᵀ
  ⟨d, p, h, β, h', a, b, fun i j => ⟨integer_matrix_iff_scalar_multiple.2 ⟨A, e⟩ i j, integer_matrix_iff_scalar_multiple.2 ⟨B, e'⟩ i j⟩⟩
theorem scaled_hom_has_inverse (h : multiplier_structure D D' d α) : ∃ β, multiplier_structure D' D d β ∧ β * α = 1 ∧ α * β = 1 :=
  h.2.2.imp fun _ ⟨a, b, e, f⟩ => ⟨⟨h.1, a, α, h.2.1, e, b, fun i j => (f j i).symm⟩, b, e⟩
theorem scaled_hom_integer_matrix_exists (h : multiplier_structure D D' d α) : ∃ A, map_int_to_rat A = (d : ℚ) • α := integer_matrix_iff_scalar_multiple.1 fun i j => (h.2.2.choose_spec.2.2.2 i j).1
theorem mul_integral_extension_automorphism_3 {β : algebraic_structure_data_centralizer_adjoin_approximation E.n D'.n ℚ} (h : multiplier_structure D D' d α) (h' : multiplier_structure D' E N β) : ∃ d, multiplier_structure D E d (β * α) :=
  let ⟨α', a, b, c⟩ := scaled_hom_has_inverse h; let ⟨β', a', b', c'⟩ := scaled_hom_has_inverse h'
  inverse_pair_gives_scaled_hom (hom_compose h.2.1 h'.2.1) (hom_compose a'.2.1 a.2.1) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', b', Matrix.one_mul, b])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc α, c, Matrix.one_mul, c'])
theorem scaled_hom_implies_lattice_hom (h : multiplier_structure D D' d α) : D.matroid_isomorphism D' α := by
  obtain ⟨β, -, a, b⟩ := scaled_hom_has_inverse h
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [a, rank_one, Fintype.card_fin] at e
  rw [b, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.2.1⟩
theorem lattice_hom_implies_scaled_hom (h : D.matroid_isomorphism D' α) : ∃ d, multiplier_structure D D' d α := by
  obtain ⟨β, a, b⟩ := full_rank_square_matrix_invertible h.1 h.2.1
  refine inverse_pair_gives_scaled_hom h.2.2 ⟨equiv_inverse_is_equiv h.2.2.1 a b, fun y m => ?_⟩ b a
  obtain ⟨x, k, rfl⟩ := (equiv_implies_bijective_and_image_containment h).2 m
  exact ((hom_composition_action β α x).symm.trans (by rw [b, hom_identity_action])).symm.subst (motive := (· ∈ D.X)) k
theorem map_smul_compat_power_series_valuation_galois {n : ℕ} (c : ℤ) (A : sq_matrix n ℤ) : map_int_to_rat (c • A) = (c : ℚ) • map_int_to_rat A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem map_add_compat {n : ℕ} (A B : sq_matrix n ℤ) : map_int_to_rat (A + B) = map_int_to_rat A + map_int_to_rat B := Matrix.ext fun _ _ => Int.cast_add _ _
theorem map_preserves_one_power_series_valuation_galois {n : ℕ} : map_int_to_rat (1 : sq_matrix n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem matrix_product_scalar_identity {A : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℤ} {B : algebraic_structure_data_centralizer_adjoin_approximation D.n D'.n ℤ} (a : map_int_to_rat A = (d : ℚ) • α) (b : map_int_to_rat B = (d : ℚ) • β) (e : α * β = 1) :
    A * B = ((d ^ 2 : ℕ) : ℤ) • (1 : sq_matrix D'.n ℤ) := norm_injective (by
  rw [mul_integral_extension_automorphism_2, a, b, Matrix.smul_mul, Matrix.mul_smul, e, map_smul_compat_power_series_valuation_galois, map_preserves_one_power_series_valuation_galois, smul_smul, Int.cast_natCast, pow_two, Nat.cast_mul])
theorem unit_in_set_implies_coprime (h : γ ∈ D.tag_of M) : congruent_mod_n M γ.1 1 := (((field_property_instance D M).1 γ).1 h).2
theorem coprime_with_N_implies_in_set (h : γ ∈ D.tag_of N) (c : congruent_mod_n M γ.1 1) : γ ∈ D.tag_of M := Subgroup.subset_closure ⟨(((field_property_instance D N).1 γ).1 h).1, c⟩
theorem set_member_has_divisor (h : γ ∈ D.tag_of M) : ∃ d, multiplier_structure D D d (map_int_to_rat γ.1) := lattice_hom_implies_scaled_hom ((field_property_instance D M).2 γ (((field_property_instance D M).1 γ).1 h).1)
theorem lift_to_set_member {B : sq_matrix D.n ℤ} (h : D.matroid_isomorphism D (map_int_to_rat B)) (c : congruent_mod_n M B 1) : ∃ γ ∈ D.tag_of M, γ.1 = B := by
  obtain ⟨β, a, -⟩ := full_rank_square_matrix_invertible h.1 rfl
  have k := congrArg det (parabolic_automorphism_structure.transpose_relation h.2.2.1 a)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (M_nonsingular D.mem), ← Int.cast_det, ← Int.cast_mul] at k
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 (.of_mul_eq_one _ (Int.cast_eq_one.1 k))
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => norm_injective ?_, ?_⟩, c⟩, rfl⟩
  · rw [mul_integral_extension_automorphism_2, mul_integral_extension_automorphism_2, ad_compatibility_int_rational, ad_compatibility_int_rational, embedding_mul_vec]; exact h.2.2.1 _
  · rw [← bounded_lattice_approximation.linear_action_on_integer_vector_matches_real_embedding]; exact (special_perm_commutes_with_product D D _ h).1
theorem unit_product_conjugation {n : ℕ} {A B U : sq_matrix n ℤ} (e : A * B = 1) (c : congruent_mod_n M U 1) : congruent_mod_n M (A * (U * B)) 1 := by
  simpa [e] using approx_cong_mul (congruent_mod_N_refl (A := A)) (approx_cong_mul c (congruent_mod_N_refl (A := B)))
theorem unit_power_preserves_coprime {n : ℕ} {A : sq_matrix n ℤ} (c : congruent_mod_n M A 1) (e : ℕ) : congruent_mod_n M (A ^ e) 1 := by
  induction e with
  | zero => rw [pow_zero]; exact congruent_mod_N_refl
  | succ e a => simpa [pow_succ] using approx_cong_mul a c
theorem right_factor_coprime {n : ℕ} {A B : sq_matrix n ℤ} (a : congruent_mod_n M A 1) (c : congruent_mod_n M (A * B) 1) : congruent_mod_n M B 1 := by
  simpa using relation_M_transitive (relation_M_symmetric (approx_cong_mul a (congruent_mod_N_refl (A := B)))) c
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
theorem divisibility_coprime_base {x : ℤ} (d : ℕ) : 0 < d → (M : ℤ) ^ (d + 1) ∣ d * x → (M : ℤ) ∣ x := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro p h
    by_cases c : M.Coprime d
    · exact (Nat.isCoprime_iff_coprime.2 c).dvd_of_dvd_mul_left ((dvd_pow_self _ d.succ_ne_zero).trans h)
    obtain ⟨l, lp, a, e, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.1 c
    have e0 := Nat.pos_of_mul_pos_left p
    have lt : e < l * e := (Nat.lt_mul_iff_one_lt_left e0).2 lp.one_lt
    refine ih e lt e0 ((pow_dvd_pow _ lt).trans ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 lp.ne_zero)).1 ?_))
    rw [← mul_assoc, ← Nat.cast_mul]
    exact (pow_succ' (M : ℤ) _ ▸ mul_dvd_mul_right (Int.natCast_dvd_natCast.2 a) _).trans h

variable {C : D.galois_descent_data_approximation_admissibility} {C' : D'.galois_descent_data_approximation_admissibility} {σ : ℂ ≃+* ℂ} {u u' : ℕ → sq_matrix D.n ℤ}
theorem galois_equivariant_pair_implies_approx_sequence (m : C.is_Galois_equivariant_pair σ y y' u) : approx_sequence u := (C.wf _ _ _ _ m).2.2.2.1
theorem divisor_index_coprime_equiv {n : ℕ} {u : ℕ → sq_matrix n ℤ} (c : approx_sequence u) (p : 0 < N) (d : M ∣ N) : congruent_mod_n M (u M) 1 ↔ congruent_mod_n M (u N) 1 :=
  ⟨relation_M_transitive (relation_M_symmetric (c M N p d)), relation_M_transitive (c M N p d)⟩
theorem scaling_preserves_relation_representation_galois_scaled_hom (m : C.is_Galois_equivariant_pair σ y y' u) (h : γ ∈ D.tag_of 3) : C.is_Galois_equivariant_pair σ y (multiplicative_action_instance γ y') fun N => γ.1 * u N := ((zero_ring_subsingleton D (transfer_from_class C) σ y y' u m).2.2.1 γ h).1
theorem two_relations_factor {z : vec_2 D.n ℝ} (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C.is_Galois_equivariant_pair σ y z u') :
    ∃ β ∈ D.tag_of 3, z = multiplicative_action_instance β y' ∧ ∀ N, 0 < N → congruent_mod_n N (u' N) (β.1 * u N) := by
  simpa using (zero_ring_subsingleton D (transfer_from_class C) σ y y' u m).2.1 1 (one_mem _) z u' ((bounded_lattice_approximation.gl_rep_one y).symm ▸ m')
theorem same_relation_implies_coprime_ratio (f : trivial_stabilizer_condition) (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C.is_Galois_equivariant_pair σ y y' u') (p : 0 < N) : congruent_mod_n N (u' N) (u N) := by
  obtain ⟨β, a, b, c⟩ := two_relations_factor m m'
  simpa [f D β a _ (C.wf _ _ _ _ m).2.1 b.symm] using c N p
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
theorem secondary_result (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {x : ℂ} {S : Set ℂ} (c : S.Countable) (h : ∀ σ : ℂ ≃+* ℂ, (∀ a, IsAlgebraic ℚ a → σ a = a) → σ x ∈ S) :
    IsAlgebraic ℚ x := IsAlgebraic.restrictScalars ℚ (show IsAlgebraic algebraic_closure_Q_in_C x from (property_N matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C ((Algebraic.countable ℚ ℂ).mono fun _ a =>
  mem_algebraicClosure_iff.1 a).to_subtype).2.1 x (c.mono fun _ ⟨σ, s, e⟩ => e ▸ h σ fun a k => s a (mem_algebraicClosure_iff.2 k)))
theorem ratio_algebraicity (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (p : 0 < M) (d : 3 ∣ M) (h : polynomial_data_structure C y) (i j) : IsAlgebraic ℚ (C.θ M y i / C.θ M y j) :=
  haveI : Countable (sq_matrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (gl_int D.n) := Units.val_injective.countable
  secondary_result property_N (Set.countable_range fun γ : gl_int D.n => C.θ M (multiplicative_action_instance γ y) i / C.θ M (multiplicative_action_instance γ y) j) fun σ s => by
    obtain ⟨u, m, -⟩ := exists_compatible_pair_with_theta_invariance three_pos dvd_rfl (s _ (C.base 3 three_pos dvd_rfl).2) h.1 fun i j => s _ (h.2 i j)
    obtain ⟨y', v, m', c⟩ := (C.ex M σ p d (s _ (C.base M p d).2)).1 y h.1
    obtain ⟨β, -, rfl, -⟩ := two_relations_factor m m'
    exact ⟨β, (theta_ratio_preserved_under_sigma p d (s _ (C.base M p d).2) m' c i j).symm⟩

theorem map_submodule_by_linear (fn : homomorphism_compatibility) {α₁ : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {u₀ : ℕ → sq_matrix D.n ℤ} {v v₀ v₁ : ℕ → sq_matrix D'.n ℤ} {z : vec_2 D'.n ℝ} (h : multiplier_structure D D' d α)
    (h₁ : multiplier_structure D D' N α₁) (p : 0 < M) (t : 3 ∣ M) (c₀ : approx_sequence u₀) (c₁ : approx_sequence v₁) (i : ad_mul_vec_swap_right v₀ * ad_mul_vec_swap_right v₁ = 1) (l : ad_mul_vec_swap_right v₀ * mod_p_map α = mod_p_map α₁ * ad_mul_vec_swap_right u₀)
    (m : C.is_Galois_equivariant_pair σ y y' u) (m' : C'.is_Galois_equivariant_pair σ (transpose_2 α y) z v) (a : congruent_mod_n (M * d ^ 2) (u (M * d ^ 2)) (u₀ (M * d ^ 2))) (b : congruent_mod_n M (v M * v₁ M) 1) :
    ∃ w, C'.is_Galois_equivariant_pair σ (transpose_2 α y) (transpose_2 α₁ y') w ∧ canonical_submodule_pair u w α α₁ ∧ congruent_mod_n M (w M) (v M) := by
  obtain ⟨β, hb, li, rfl⟩ := fn D D' C C' σ α y y' z u v h.2.1 m m'
  obtain ⟨u', w, -⟩ := (zero_ring_subsingleton D (transfer_from_class C) σ _ _ u m).1
  obtain ⟨v', w', -⟩ := (zero_ring_subsingleton D' (transfer_from_class C') σ _ _ v m').1
  obtain ⟨α', k, -, matrix_left_inverse⟩ := scaled_hom_has_inverse h
  obtain ⟨β₁, j, delta_x_expansion_sum, -⟩ := scaled_hom_has_inverse h₁
  obtain ⟨A, eA⟩ := scaled_hom_integer_matrix_exists h
  obtain ⟨B, eB⟩ := scaled_hom_integer_matrix_exists k
  obtain ⟨_, hc⟩ := mul_integral_extension_automorphism_3 j (lattice_hom_implies_scaled_hom ⟨((trace_divisibility_and_approximation D D' u u' v v' α w w').1 β li).1.trans (scaled_hom_implies_lattice_hom h).1, (scaled_hom_implies_lattice_hom h).2.1, hb⟩).choose_spec
  rw [equiv_iff_rational_matrix_eq w.c w'.c] at li
  have q := Nat.mul_pos p (pow_pos h.1 2)
  have co := (w'.c.mul (((approx_sequence.const A).mul (w.symm.c.mul c₀)).mul (.const B))).mul c₁
  have e1 : mod_p_map β = ad_mul_vec_swap_right v * (mod_p_map α * ad_mul_vec_swap_right u') := by rw [← Matrix.mul_assoc, li, Matrix.mul_assoc, w.i, Matrix.mul_one]
  have e2 : mod_p_map β₁ = ad_mul_vec_swap_right u₀ * (mod_p_map α' * ad_mul_vec_swap_right v₁) := by
    rw [← Matrix.one_mul (ad_mul_vec_swap_right u₀), ← rat_matrix_det_one, ← delta_x_expansion_sum, rat_matrix_det_mul, Matrix.mul_assoc (mod_p_map β₁), ← l, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (mod_p_map α), ← rat_matrix_det_mul, matrix_left_inverse, rat_matrix_det_one, Matrix.one_mul, i, Matrix.mul_one]
  have g_inverse_lipschitz : ad_mul_vec_swap_right (fun N => v N * (A * (u' N * u₀ N) * B) * v₁ N) = mod_p_map (((d ^ 2 : ℕ) : ℚ) • (β * β₁)) := by
    simp only [approx_to_adic_matrix_mul, of_real_implies_complex, eA, eB, map_smul, rat_matrix_det_mul, e1, e2, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, pow_two,
      Nat.cast_mul]
  obtain ⟨G, gb_result⟩ := integral_lift_via_coprime_denominator co g_inverse_lipschitz
  have ad_orthogonality : A * (1 : sq_matrix D.n ℤ) * B = ((d ^ 2 : ℕ) : ℤ) • (1 : sq_matrix D'.n ℤ) := by rw [Matrix.mul_one, matrix_product_scalar_identity eA eB matrix_left_inverse]
  have g := relation_M_transitive (relation_M_symmetric ((zmod_matrix_equiv_iff co (.const G)).2 (by rw [g_inverse_lipschitz, gb_result, of_real_implies_complex]) _ q)) (approx_cong_mul (approx_cong_mul congruent_mod_N_refl (approx_cong_mul (approx_cong_mul congruent_mod_N_refl
    (relation_M_transitive (approx_cong_mul congruent_mod_N_refl (relation_M_symmetric a)) (w.inv _ q).1)) congruent_mod_N_refl)) congruent_mod_N_refl)
  rw [ad_orthogonality, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at g
  choose Z one_point_weighted_sum_probabilistic_independence_bounds using g
  have eventually_property_c_at_top : map_int_to_rat (v (M * d ^ 2) * v₁ (M * d ^ 2) + (M : ℤ) • of Z) = β * β₁ := (lift_factorization_existence (pow_pos h.1 2)).1 (by
    rw [gb_result]; ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (one_point_weighted_sum_probabilistic_independence_bounds i j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.add_apply, of_apply] at this ⊢
    push_cast at this ⊢; linear_combination -this)
  obtain ⟨γ, g1, g2⟩ := lift_to_set_member (M := M) (eventually_property_c_at_top ▸ scaled_hom_implies_lattice_hom hc) (relation_M_transitive (fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl)
    (relation_M_transitive (relation_M_symmetric ((w'.c.mul c₁) M _ q (Dvd.intro _ rfl))) b))
  have bounded_height_and_index_main_implication : map_int_to_rat γ⁻¹.1 * β = α₁ := by
    rw [← Matrix.mul_one β, ← delta_x_expansion_sum, ← Matrix.mul_assoc β, ← eventually_property_c_at_top, ← g2, ← Matrix.mul_assoc, (gl_int_to_matrix_R_inv γ).2, Matrix.one_mul]
  have n := scaling_preserves_relation_representation_galois_scaled_hom m' (inv_mem (set_antitone_in_M t g1))
  rw [← hom_group_action_equiv] at n
  refine ⟨_, (bounded_height_and_index_main_implication ▸ hom_composition_action _ β y' :).symm ▸ n, (equiv_iff_rational_matrix_eq w.c (galois_equivariant_pair_implies_approx_sequence n)).2 ?_, by simpa using approx_cong_mul (unit_in_set_implies_coprime (inv_mem g1)) congruent_mod_N_refl⟩
  rw [approx_to_adic_matrix_mul, of_real_implies_complex, Matrix.mul_assoc, li, ← Matrix.mul_assoc, ← rat_matrix_det_mul, bounded_height_and_index_main_implication]
theorem move (fn : homomorphism_compatibility) : conjugate_symmetry_step := by
  intro D D' C C' σ d α y y' u h z m c
  obtain ⟨_, v, m', c'⟩ := (C'.ex 3 σ three_pos dvd_rfl z).1 _ (h.2.1.2 y (C.wf _ _ _ _ m).1)
  obtain ⟨w, a, l, -⟩ := map_submodule_by_linear fn (v₀ := fun _ => 1) h h three_pos dvd_rfl (.const 1) (.const 1) (by simp [one_in_subgroup]) (by simp [one_in_subgroup]) m m' c
    (by simpa using c')
  refine ⟨w, a, l, fun Q q k j => ?_⟩
  obtain ⟨β, b, -, k_leq_R_bound⟩ := scaled_hom_has_inverse h
  obtain ⟨A, eA⟩ := scaled_hom_integer_matrix_exists h
  obtain ⟨B, eB⟩ := scaled_hom_integer_matrix_exists b
  rw [equiv_iff_rational_matrix_eq (galois_equivariant_pair_implies_approx_sequence m) (galois_equivariant_pair_implies_approx_sequence a)] at l
  have t := pow_pos q (j * (d ^ 2 + 1))
  have e := relation_M_transitive ((equiv_int_iff_matrix_eq (galois_equivariant_pair_implies_approx_sequence m) (galois_equivariant_pair_implies_approx_sequence a)).2 (by rw [eA, map_smul, Matrix.mul_smul, Matrix.smul_mul, l]) _ t) (approx_cong_mul congruent_mod_N_refl (k _))
  refine (divisor_index_coprime_equiv (galois_equivariant_pair_implies_approx_sequence a) t (pow_dvd_pow _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))).2 fun r s => divisibility_coprime_base _ (pow_pos h.1 2) ?_
  have := approx_cong_mul e (congruent_mod_N_refl (A := B)) r s
  rwa [Matrix.mul_one, Matrix.mul_assoc, ← sub_one_mul, matrix_product_scalar_identity eA eB k_leq_R_bound,
    Matrix.mul_smul, Matrix.mul_one, Nat.cast_pow, pow_mul, ← Nat.cast_pow] at this

variable {V : ValuationSubring ℂ} {s : Finset ℂ}
theorem property_monotone_finset {s' : Finset ℂ} (l : s ⊆ s') (h : submodule_extension_structure V C Q s y) : submodule_extension_structure V C Q s' y := ⟨h.1, fun σ i k => h.2 σ i fun a m => k a (l m)⟩
theorem transfer_property_under_alpha (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (monomial_to_poly : conjugate_symmetry_step) (h : multiplier_structure D D' d α) (q : 0 < Q) (z : C'.ζ 3 ∈ s) (n : submodule_extension_structure V C Q s y)
    (k : ∀ σ u, (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → C.is_Galois_equivariant_pair σ y y u → (∀ j, congruent_mod_n (Q ^ j) (u (Q ^ j)) 1) → congruent_mod_n (3 * d ^ 2) (u (3 * d ^ 2)) 1) :
    submodule_extension_structure V C' Q s (transpose_2 α y) := by
  have p := Nat.mul_pos three_pos (pow_pos h.1 2)
  have z' := (C'.base 3 three_pos dvd_rfl).2
  refine ⟨⟨h.2.1.2 y n.1.1, fun i j => secondary_result property_N (Set.countable_singleton (C'.θ 3 (transpose_2 α y) i / C'.θ 3 (transpose_2 α y) j)) fun σ f => ?_⟩, fun σ i f => ?_⟩
  · obtain ⟨u, m, c⟩ := exists_compatible_pair_with_theta_invariance p (Dvd.intro _ rfl) (f _ (C.base _ p (Dvd.intro _ rfl)).2) n.1.1 fun i j =>
      f _ (ratio_algebraicity property_N p (Dvd.intro _ rfl) n.1 i j)
    obtain ⟨v, m', -⟩ := monomial_to_poly D D' C C' σ d α y y u h (f _ z') m c
    exact theta_ratio_preserved_under_sigma three_pos dvd_rfl (f _ z') m' (C'.wf _ _ _ _ m').2.2.1 i j
  · obtain ⟨u, m, c⟩ := n.2 σ i f
    obtain ⟨v, m', -, e⟩ := monomial_to_poly D D' C C' σ d α y y u h (f _ z z') m (k σ u f m c)
    exact ⟨v, m', e Q q c⟩
open Classical in
def theta_ratio_finset (C : D.galois_descent_data_approximation_admissibility) (M : ℕ) (y : vec_2 D.n ℝ) : Finset ℂ :=
  insert (C.ζ M) (Finset.univ.image fun a : _ × _ => C.θ M y a.1 / C.θ M y a.2)
theorem existence_galois_fixed_sequence (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (p : 0 < M) (d : 3 ∣ M) (h : polynomial_data_structure C y) (f : ∀ a ∈ theta_ratio_finset C M y, IsAlgebraic ℚ a → σ a = a) :
    ∃ u, C.is_Galois_equivariant_pair σ y y u ∧ congruent_mod_n M (u M) 1 := by
  classical
  exact exists_compatible_pair_with_theta_invariance p d (f _ (by simp [theta_ratio_finset]) (C.base M p d).2) h.1 fun i j => f _ (by simp [theta_ratio_finset]) (ratio_algebraicity property_N p d h i j)

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
