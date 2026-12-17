module
public import Proofs.elliptic_valuation
public import Proofs.valuation_approximation_automorphism
public import Proofs.height_shift_bound
public import Proofs.height_decomposition_valuation
public import Proofs.finite_nonzero_loci
public import Proofs.height_field_extension

@[expose] public section

open valuation_height_bounds_3 diophantine_approximation_height_bounds UpperHalfPlane Matrix Finset Real Module NumberField IsDedekindDomain
open scoped MatrixGroups Classical

namespace modular_forms_core.I
open H A
noncomputable section
variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]

def elliptic_special_points_set (p : ℕ) (τ : ℍ) : Set ℂ := {z | z ^ 3 = modular_j_invariant_ratio τ} ∪ {z | z ^ 2 = modular_j_invariant_ratio τ - 1728} ∪ (weber_function p · τ) '' {a | a ≠ 0}

theorem elliptic_special_points_finite (τ : ℍ) : (elliptic_special_points_set p τ).Finite :=
  have h : ∀ (n : ℕ) (t : ℂ), {z | z ^ (n + 1) = t}.Finite := fun n t =>
    (Polynomial.nthRoots (n + 1) t).finite_toSet.subset fun _ => (Polynomial.mem_nthRoots n.succ_pos).2
  ((h 2 _).union (h 1 _)).union (Set.toFinite _)

theorem special_points_integral_over_Q {τ : ℍ} (h : IsIntegral ℚ (modular_j_invariant_ratio τ)) : ∀ z ∈ elliptic_special_points_set p τ, IsIntegral ℚ z := fun z hz => integral_criterion_via_valuation_rings fun O o => by
  rcases hz with (e | e) | ⟨a, ha, rfl⟩
  · exact root_of_power_in_ring_of_integers (n := 3) (by simp) (e.out ▸ o _ h)
  · exact root_of_power_in_ring_of_integers (n := 2) (by simp) (e.out ▸ sub_mem (o _ h) (natCast_mem O 1728))
  · exact division_polynomial_in_ring (o _ (by simpa using isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (6 * p)⁻¹))) (o _ h) ha

theorem subfield_contains_elliptic_data {F : Subfield ℂ} {τ : ℍ} (h : elliptic_special_points_set p τ ⊆ F) {Q : dual_pair_separation} (c : no_nontrivial_self_pairs Q.τ) (e : modular_j_invariant_ratio Q.τ = modular_j_invariant_ratio τ) :
    Q.c₄ ∈ F ∧ Q.c₆ ∈ F ∧ modular_j_invariant_ratio τ ∈ F ∧ ∀ a b, b ≠ 0 → weber_function p a Q.τ = weber_function p b τ → Q.x p a ∈ F := by
  have a_le_t_minus_invR_times_J_with_Q : Q.c₄ ∈ F := h (.inl (.inl ((j_invariant_cubed_equals_c4 Q).symm.trans e)))
  have iterate_ack_four_le_ack_six : Q.c₆ ∈ F := h (.inl (.inr (e ▸ (j_invariant_shifted_equals_c6_sq Q).symm)))
  refine ⟨a_le_t_minus_invR_times_J_with_Q, iterate_ack_four_le_ack_six, e ▸ j_invariant_cubed_equals_c4 Q ▸ pow_mem a_le_t_minus_invR_times_J_with_Q 3, fun a b hb x => ?_⟩
  have square_cubic_bound : Q.c₄ ≠ 0 := fun z => (j_invariant_not_zero_or_1728_elliptic_curve_valuation_approximation c).1 (by simp [j_invariant_cubed_equals_c4, z])
  have product_bound_cubic_analytic_iteration_bounds : Q.c₆ ≠ 0 := fun z => (j_invariant_not_zero_or_1728_elliptic_curve_valuation_approximation c).2 (sub_eq_zero.1 (by simp [j_invariant_shifted_equals_c6_sq, z]))
  have := n_nonzero (N := p)
  convert div_mem (h (.inr ⟨b, hb, x.symm⟩)) (mul_mem (mul_mem (natCast_mem F (12 * p)) a_le_t_minus_invR_times_J_with_Q) iterate_ack_four_le_ack_six) using 1
  rw [weber_function_product_formula]; push_cast; field_simp

theorem zeta {O : ValuationSubring ℂ} (h : O.valuation p = 1) {a b : ZMod p}
    (n : O.valuation (ZMod.stdAddChar a - ZMod.stdAddChar b) < 1) : a = b := by
  by_contra c
  have m : ∀ x : ZMod p, O.valuation (ZMod.stdAddChar x) ≤ 1 := fun x => mem_ring_of_int (root_of_power_in_ring_of_integers (Fact.out : p.Prime).ne_zero (by
    rw [← AddChar.map_nsmul_eq_pow]; simp [one_mem]))
  have k : ∀ i : ℕ, O.valuation (ZMod.stdAddChar ((i : ZMod p) * (a - b)) - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := valuation_product_close ((map_mul _ _ _).trans_le (mul_le_one' (m _) (m _))) (m (-b)) (valuation_product_close (m _) (m b) ih n)
        (show O.valuation (ZMod.stdAddChar (-b) - _) < 1 by simp)
      simp only [one_mul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
      convert this using 4
      push_cast; ring
  have := Valuation.map_sum_lt O.valuation one_ne_zero fun (x : ZMod p) (_ : x ∈ univ) => k x.val
  simp [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), sub_eq_zero, c, h] at this

theorem valuation_as_exponential_elliptic_curve_valuation_approximation {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : x ≠ 0) : w.valuation L x = WithZero.exp (-valuation_log_at w x) := by
  rw [valuation_log_at, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 h)]

theorem valuation_of_unramified_integer (w : HeightOneSpectrum (𝓞 L)) {n : ℕ} (h : ¬F.frobenius_power_apply w ∣ n) : w.valuation L n = 1 := by
  simpa using F.valuation_eq_one_of_not_mem w (mt (F.mem_ideal_iff_dvd_char w n).1 h)

abbrev valid_encoding_structure_conditional_midpoint_protocol (p : ℕ) (ι : L →+* ℂ) (j j' : L) (P : dual_pair_separation) (w : HeightOneSpectrum (𝓞 L)) (s : Finset dual_pair_separation) (k : dual_pair_separation → ℕ) : Prop :=
  P ∉ s ∧ Set.InjOn (fun Q : dual_pair_separation => (Q.c₄, Q.c₆)) (insert P s : Finset dual_pair_separation) ∧ ∀ Q ∈ s,
    valuation_log_at w (6 * p : L) = 0 ∧ 0 ≤ valuation_log_at w j ∧ 0 ≤ valuation_log_at w j' ∧ 1 ≤ k Q ∧ approx_mod_integer ι w (k Q) Q.c₄ P.c₄ ∧
      approx_mod_integer ι w (k Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → approx_mod_integer ι w 1 (Q.x p a) (P.x p a)

theorem eval_sparse_power_series [IsGalois ℚ L] (hW : ultrafilter_approximation) (hE : Ext) (hC : frobenius_data_unitary_approximation_setup) (Φ : local_height) (hp : 37 ≤ p) (ι : L →+* ℂ) {τ : ℍ} (c : no_nontrivial_self_pairs τ)
    {j : L} (hj : ι j = modular_j_invariant_ratio τ) {T : Type} {Q : T → dual_pair_separation} {U : T → Sub p} {j' : T → L} (hj' : ∀ t, ι (j' t) = modular_j_invariant_ratio (Q t).τ)
    (block_to_move_alt : ∀ ρ : ℂ ≃+* ℂ, ∃ t N, N ∈ U t ∧ ρ (modular_j_invariant_ratio τ) = modular_j_invariant_ratio (Q t).τ ∧
      (∀ a, a ≠ 0 → ρ (weber_function p a τ) = weber_function p (N *ᵥ a) (Q t).τ) ∧ ρ (std_add_char_zmod p) = std_add_char_zmod p ^ N.det.val)
    (w : HeightOneSpectrum (𝓞 L)) {y : ℕ} (ly : F.frobenius_power_apply w ^ 2 ≤ y) (reduction_coordinate_height_dichotomy : ¬F.frobenius_power_apply w ∣ 6 * p)
    (poly_f : std_add_char_zmod p ∈ ι.fieldRange) (r1 : elliptic_special_points_set p τ ⊆ ι.fieldRange) (r2 : ∀ t, elliptic_special_points_set p (Q t).τ ⊆ ι.fieldRange)
    (real_inequality_convexity : ∀ B, elliptic_special_points_set p (farey_transform (F.frobenius_power_apply w) B τ) ⊆ ι.fieldRange) (ex : ∀ t X, perm_preserves_agreement_sets X τ (Q t).τ → X.det ≠ F.frobenius_power_apply w)
    (fx : ∀ ρ, valuation_approximately_fixed w ρ → ρ j = j) (v0 : w.valuation L j = 1) (v1 : w.valuation L (j - 1728) = 1) :
    ∃ t s k, valid_encoding_structure_conditional_midpoint_protocol p ι j (j' t) (Q t) w s k ∧ (residue_char_at_height_one w : ℝ) ≤ ∑ R ∈ s, (lo y (U t) τ R.τ * k R : ℝ) := by
  have hl := F.residue_char_prime w
  obtain ⟨O, o⟩ := (hW L).2.2.2 ι w
  have lt : ∀ x, O.valuation (ι x) < 1 ↔ w.valuation L x < 1 := fun x => O.mem_nonunits_iff.symm.trans (o x).2
  have le : ∀ x z, z ≠ 0 → (O.valuation (ι x) ≤ O.valuation (ι z) ↔ w.valuation L x ≤ w.valuation L z) := fun x z h => by
    rw [← div_le_one₀ (by simpa [zero_lt_iff] using h), ← div_le_one₀ (b := w.valuation L z) (by simpa [zero_lt_iff] using h),
      ← map_div₀, ← map_div₀, ← map_div₀, O.valuation_le_one_iff, (o _).1]
  have eq : ∀ x, w.valuation L x = 1 → O.valuation (ι x) = 1 := fun x h =>
    le_antisymm (mem_ring_of_int ((o x).1.2 h.le)) (not_lt.1 (mt (lt x).1 h.not_lt))
  obtain ⟨σ, f1, f2⟩ := iterated_frobenius w
  obtain ⟨ρ, hρ⟩ := (hE L ι).1 (ι.comp σ.toRingEquiv.toRingHom)
  have fr : ∀ z ∈ ι.fieldRange, z ∈ O → O.valuation (ρ z - z ^ F.frobenius_power_apply w) < 1 := by
    rintro _ ⟨x, rfl⟩ h
    simpa [hρ] using (lt _).2 (f1 x ((o x).1.1 h))
  obtain ⟨t, N, hN, e, ex', ζ⟩ := block_to_move_alt ρ
  obtain ⟨P, rfl⟩ := every_tau_is_a_period_point τ
  have v6 := valuation_of_unramified_integer w reduction_coordinate_height_dichotomy
  have h : (6 * p : ℂ)⁻¹ ∈ O := by simpa [map_ofNat] using (o (6 * p : ℕ)⁻¹).1.2 (by rw [map_inv₀, v6, inv_one])
  have u0 := eq _ v0
  have u1 := eq _ v1
  have primrec_snd_unpair := valuation_preserved_under_close (by rw [map_pow, u0, one_pow]) (fr _ ⟨_, rfl⟩ (int_of_valuation_le_one u0.le))
  have witt_vector_generator_root_height_bounds_3_2 := valuation_preserved_under_close (by rw [map_pow, u1, one_pow]) (fr _ ⟨_, rfl⟩ (int_of_valuation_le_one u1.le))
  simp only [map_sub, map_ofNat, hj, e] at u0 u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2
  have ring_hom := int_of_valuation_le_one u0.le
  have alg_hom_rename : w.valuation L (j' t) = 1 := le_antisymm ((o _).1.1 (int_of_valuation_le_one (hj' t ▸ primrec_snd_unpair.le))) (not_lt.1 fun z =>
    primrec_snd_unpair.not_lt (hj' t ▸ (lt _).2 z))
  rw [j_invariant_cubed_equals_c4, map_pow, pow_eq_one_iff_left (by simp)] at u0 primrec_snd_unpair
  rw [j_invariant_shifted_equals_c6_sq, map_pow, pow_eq_one_iff_left (by simp)] at u1 witt_vector_generator_root_height_bounds_3_2
  have relative_measure_of_cell_submodule : (F.frobenius_power_apply w : L) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have diagonal_twist : N.det = F.frobenius_power_apply w := zeta (valuation_two_three_p h).2.2 (by
    have := fr _ poly_f (teichmuller_ring_element_in_O (N := p) (Subring.subset_closure rfl))
    rwa [ζ, std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, nsmul_one,
      ZMod.natCast_zmod_val] at this)
  obtain ⟨S, s1, s2⟩ := implies_loc Φ hl reduction_coordinate_height_dichotomy (by simpa using (lt _).2 (F.valuation_of_char_lt_one w)) h u0 u1 primrec_snd_unpair witt_vector_generator_root_height_bounds_3_2 diagonal_twist
    (fun a ha => ex' a ha ▸ fr _ (r1 (.inr ⟨a, ha, rfl⟩)) (division_polynomial_in_ring h ring_hom ha))
    (by simpa [← e, ← hj, hρ] using (le _ _ relative_measure_of_cell_submodule).2 (f2 j v0.le fx))
  have : Nonempty dual_pair_separation := ⟨P⟩
  choose! R X x1 C0prime_lower_bound n0_cubed_le_n delta_le_v0_times_2T choice_dimension_positive n_le_T_choice_cardinality_bounds_2 C_h_le_C0_v0_2T using fun B b => (s2 B b).2
  have ne : ∀ B ∈ S, modular_j_invariant_ratio (R B).τ ≠ modular_j_invariant_ratio (Q t).τ := fun B b z => by
    obtain ⟨g, z⟩ := (j_invariant_six_properties_conjunction.1.2 _ _).1 z
    exact ex t _ (z ▸ relation_trans_composition (sl2z_action_maps_tau g _) (x1 B b)) (by rw [det_mul, g.2, one_mul, C0prime_lower_bound B b])
  have inj : ∀ B ∈ S, ∀ B' ∈ S, modular_j_invariant_ratio (R B).τ = modular_j_invariant_ratio (R B').τ → B = B' := fun B b B' b' z =>
    j_invariant_injective_on_l_level hl c ((delta_le_v0_times_2T B b).symm.trans (z.trans (delta_le_v0_times_2T B' b')))
  have g1 := fun B b => subfield_contains_elliptic_data (real_inequality_convexity B) (D.preservation_of_property_under_equivalence c (x1 B b)) (delta_le_v0_times_2T B b)
  have g2 := subfield_contains_elliptic_data (r2 t) (D.transport_under_sigma hC c e) rfl
  obtain ⟨d, hd⟩ : ∃ d : dual_pair_separation → L, ∀ B ∈ S, ι (d (R B)) = modular_j_invariant_ratio (R B).τ - modular_j_invariant_ratio (Q t).τ :=
    ⟨fun R => Function.invFun ι (modular_j_invariant_ratio R.τ - modular_j_invariant_ratio (Q t).τ), fun B b =>
      Function.invFun_eq (sub_mem (delta_le_v0_times_2T B b ▸ (g1 B b).2.2.1) g2.2.2.1)⟩
  have d0 : ∀ B ∈ S, d (R B) ≠ 0 := fun B b z => ne B b (sub_eq_zero.1 (by rw [← hd B b, z, map_zero]))
  have d1 : ∀ B ∈ S, 0 < valuation_log_at w (d (R B)) := fun B b => by
    have := (lt _).1 (hd B b ▸ delta_le_v0_times_2T B b ▸ (s2 B b).1)
    rwa [valuation_as_exponential_elliptic_curve_valuation_approximation (d0 B b), ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero] at this
  have cg : ∀ B ∈ S, ∀ z z', z - z' ∈ ι.fieldRange → O.valuation (z - z') = O.valuation (modular_j_invariant_ratio (R B).τ - modular_j_invariant_ratio (Q t).τ) →
      approx_mod_integer ι w (valuation_log_at w (d (R B))).toNat z z' := fun B b z z' ⟨a, ha⟩ k => ⟨a, ha, by
    rw [Int.toNat_of_nonneg (d1 B b).le, ← valuation_as_exponential_elliptic_curve_valuation_approximation (d0 B b), ← le _ _ (d0 B b), hd B b, ← k]
    exact (congrArg _ ha).le⟩
  refine ⟨t, S.image R, fun R => (valuation_log_at w (d R)).toNat, ⟨fun z => ?_, fun a ha b hb z => ?_, fun a ha => ?_⟩, ?_⟩
  · obtain ⟨B, b, z⟩ := mem_image.1 z
    exact ne B b (by rw [z])
  · have z : modular_j_invariant_ratio a.τ = modular_j_invariant_ratio b.τ := by rw [j_invariant_cubed_equals_c4, j_invariant_cubed_equals_c4, (Prod.mk.inj z).1]
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨B, x, rfl⟩ <;>      rcases hb with rfl | ⟨B', x', rfl⟩
    exacts [rfl, absurd z.symm (ne _ x'),     absurd z (ne _ x), congrArg R (inj _ x _ x' z)]
  · obtain ⟨B, b, rfl⟩ := mem_image.1 ha
    refine ⟨by simpa [valuation_log_at] using congrArg WithZero.log v6, by simp [valuation_log_at, v0], by simp [valuation_log_at, alg_hom_rename],
      Int.lt_toNat.2 (d1 B b), cg B b _ _ (sub_mem (g1 B b).1 g2.1) (choice_dimension_positive B b),
      cg B b _ _ (sub_mem (g1 B b).2.1 g2.2.1) (n_le_T_choice_cardinality_bounds_2 B b), fun a ha => ?_⟩
    obtain ⟨k, a', n, z⟩ := C_h_le_C0_v0_2T B b a ha
    obtain ⟨x, hx⟩ := sub_mem ((g1 B b).2.2.2 a a' n z) (g2.2.2.2 a a ha rfl)
    refine ⟨x, hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | x0
    · simp
    have := (lt x).1 (hx ▸ k)
    rw [valuation_as_exponential_elliptic_curve_valuation_approximation x0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at this
    rw [valuation_as_exponential_elliptic_curve_valuation_approximation x0, WithZero.exp_le_exp]; omega
  · rw [prod_congr rfl fun B b => by rw [← delta_le_v0_times_2T B b, ← hd B b], ← map_prod, ← map_prod, ← map_natCast ι, le _ _ relative_measure_of_cell_submodule,
      valuation_as_exponential_elliptic_curve_valuation_approximation relative_measure_of_cell_submodule, valuation_as_exponential_elliptic_curve_valuation_approximation (prod_ne_zero_iff.2 d0), WithZero.exp_le_exp, neg_le_neg_iff, F.height_one_sum_on_finset_product _ _ _ d0] at s1
    rw [sum_image fun B b B' b' z => inj B b B' b' (by rw [z])]
    refine (Int.cast_le.2 s1).trans ?_
    push_cast
    refine sum_le_sum fun B b => ?_
    rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg (d1 B b).le]
    refine le_mul_of_one_le_left (Int.cast_nonneg (d1 B b).le) (Nat.one_le_cast.2 (lower_bound_on_lo c (x1 B b) (fun z => reduction_coordinate_height_dichotomy ?_)
      (n0_cubed_le_n B b ▸ hN) (by omega) (by rw [C0prime_lower_bound B b]; exact_mod_cast (by simpa using ly))))
    rw [← n0_cubed_le_n B b, z, det_zero, eq_comm, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq Fact.out hl] at diagonal_twist
    exact diagonal_twist ▸ dvd_mul_left _ _

theorem height_sum_over_finset {ι : Type} (s : Finset ι) (b : ι → HeightOneSpectrum (𝓞 L) → ℝ) (h : ∀ i ∈ s, (b i).support.Finite) :
    weighted_log_norm_sum_modular_forms_core (∑ i ∈ s, b i) = ∑ i ∈ s, weighted_log_norm_sum_modular_forms_core (b i) := by
  simp only [weighted_log_norm_sum_modular_forms_core, Finset.sum_apply, sum_mul, ← sum_div]
  rw [finsum_sum_comm]
  exact fun i hi => (h i hi).subset fun w => left_ne_zero_of_mul

theorem valuation_max_bound_by_height (x : L) : weighted_log_norm_sum_modular_forms_core (fun w => max 0 (valuation_log_at w x : ℝ)) ≤ ht x := by
  rw [weighted_log_norm_sum_modular_forms_core, div_le_iff₀' (Nat.cast_pos.2 finrank_pos), show ht x = ht x⁻¹ by rw [ht, ht, Height.logHeight₁_inv],
    finrank_mul_height_eq_logHeight]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => posLog_nonneg) (le_of_eq ?_)
  simp [valuation_log_at]

end
end modular_forms_core.I
