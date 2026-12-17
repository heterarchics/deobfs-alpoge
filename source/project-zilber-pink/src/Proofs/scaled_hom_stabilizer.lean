import Proofs.valuation_ring_lift
import Proofs.int_rat_matrix_embedding
import Proofs.distinguished_set_properties
import Proofs.algebra_pairing_rational_transfer
import Proofs.congruence_subgroup_action

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4 almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open almost_complex_lattice_automorphic.matrix_degree_bounded (multiplier_structure transpose_2 admissible_moduli)
open almost_complex_lattice_automorphic.transfer_structure_congruence.p_adic_density_averaging (normalize_proportional)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {α : algebraic_structure_data_centralizer_adjoin_approximation D'.n D.n ℚ} {β : algebraic_structure_data_centralizer_adjoin_approximation D.n D'.n ℚ} {d M N Q p : ℕ} {y y' : vec_2 D.n ℝ} {γ : gl_int D.n}

def trivial_stabilizer_condition : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic), ∀ γ ∈ D.tag_of 3, ∀ y ∈ D.X, multiplicative_action_instance γ y = y → γ = 1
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
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.Q
