import Proofs.bivariate_height_bound
import Proofs.minimal_poly_frobenius_degree
import Proofs.valuation_root_multiplicity
import Proofs.transcendental_separable_extensions
import Proofs.valuation_frobenius_expansion

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial IntermediateField Module WithZero D
open height_bound_transcendence (algebraic_closure_Q_galois_stabilizer_arithmetic theory_with_continuous_lub integral_covering_and_lifting step_function_structure_matrix_step_filtration_foundations)
open valuation_derivation_degree.V char_p_frobenius_coefficients

private theorem push_decomposes_as_sum {K Ω : Type} [Field K] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic K] [transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic K] [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω]
    [transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (m : field_extension_with_base_equiv algebraic_closure_Q_galois_stabilizer_arithmetic K algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (D : divisibility_by_linear_factor algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (P : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic K) :
    m.push D P = ∑ Q ∈ (m.mmap_fiber_finite P).toFinset, D Q := by
  classical
  rw [field_extension_with_base_equiv.push, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.single_apply, ← Finset.sum_filter]
  exact Finset.sum_subset (fun Q h => by simpa using (Finset.mem_filter.1 h).2) fun Q h h' =>
    by_contra fun c => h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 c, by simpa using h⟩)

private theorem root_multiplicity_degree_bound_height_bound_transcendence (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) (k : algebraic_closure_Q_galois_stabilizer_arithmetic → ℕ) {p : algebraic_closure_Q_galois_stabilizer_arithmetic[X]} (hp : p ≠ 0)
    (h : ∀ b ∈ S, (X - C b) ^ k b ∣ p) : ∑ b ∈ S, k b ≤ p.natDegree := by
  have hd : ∏ b ∈ S, (X - C b) ^ k b ∣ p :=
    Finset.prod_dvd_of_coprime (fun b _ b' _ kernel_nonzero =>
      (pairwise_coprime_X_sub_C (s := id) Function.injective_id kernel_nonzero).pow) h
  have := natDegree_le_of_dvd hd hp
  rw [natDegree_prod_of_monic _ _ fun b _ => (monic_X_sub_C _).pow _] at this
  simpa using this

theorem intermediate_field_integral_subalgebra : norm_degree_bound := by
  intro Ω _ _ curry_pair g n s S hgen degree_bound_eq_2 hg h_pred_trace_3 hS
  classical
  have : transcendental_extension_class_valuation_derivation_degree algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨⟨curry_pair.t, curry_pair.transcendental, curry_pair.finite⟩⟩
  have := curry_pair.finite
  set t := curry_pair.t with h_t_def_2
  have hsep : transcendental_separable_char_p_frobenius_coefficients algebraic_closure_Q_galois_stabilizer_arithmetic t := ⟨curry_pair.transcendental, inferInstance⟩
  have htne : ∀ b : algebraic_closure_Q_galois_stabilizer_arithmetic, t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b ≠ 0 := fun b h => curry_pair.transcendental (by
    rw [show curry_pair.t = algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b from sub_eq_zero.1 h]
    exact isAlgebraic_algebraMap b)
  have hgg : g = genus algebraic_closure_Q_galois_stabilizer_arithmetic Ω := by
    obtain ⟨N, hN⟩ := hgen
    refine valuation_derivation_degree.V.integral_covering_and_lifting.eq ⟨N, fun D hD => ?_⟩
    refine Eq.trans ?_ (hN D hD)
    congr 2
    exact congrArg (fun M : Submodule algebraic_closure_Q_galois_stabilizer_arithmetic Ω => finrank algebraic_closure_Q_galois_stabilizer_arithmetic M) (Submodule.span_eq (valuation_derivation_degree.V.upper_degree_bound D)).symm
  have hmem : ∀ Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, Q ∈ (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻.support ↔ Q.analytic_order t < 0 := fun Q => by
    rw [Finsupp.mem_support_iff, show (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ Q = (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t Q)⁻ from rfl, valuation_of_element, Ne, negPart_eq_zero, not_le]
  have hcard : (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻.support.card = n := by
    have h : {v : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω | 1 < v.1 t} = ((eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻.support : Set (place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω)) := Set.ext fun Q => by
      rw [Finset.mem_coe, hmem, ← not_le, Q.height_nonneg_iff_valuation_le_one, not_le]; rfl
    have h' : {v : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω | 1 < v.1 t}.encard = n := degree_bound_eq_2
    rw [h, Set.encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hnN : (n : ℤ) ≤ curry_pair.adjoin_finite_rank := by
    have total_coeff_degree := transcendental_negative_degree curry_pair.transcendental
    rw [Finsupp.degree_apply] at total_coeff_degree
    have h1 : (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻.support.card • (1 : ℤ) ≤ ∑ Q ∈ (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻.support, (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ Q := negPart_nonneg (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic _ Q)
        omega
    rw [hcard, nsmul_eq_mul, mul_one] at h1
    exact h1.trans total_coeff_degree.le
  set I : divisibility_by_linear_factor algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ∑ Q ∈ (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻.support, Finsupp.single Q 1 with hI
  have h_matrix_inverse : ∀ Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, I Q = if Q.analytic_order t < 0 then 1 else 0 := fun Q => by
    rw [hI, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', hmem]
  have hId : I.degree = n := by
    rw [hI, map_sum]
    simp [hcard]
  have hn2 : 2 ≤ curry_pair.adjoin_finite_rank := by
    have hpos : 0 < curry_pair.adjoin_finite_rank := Module.finrank_pos
    by_contra hlt
    have htop : algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ = ⊤ := by
      have hb : (⊤ : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω) = ⊥ :=
        IntermediateField.finrank_eq_one_iff.1 (by
          rw [IntermediateField.finrank_top']
          change curry_pair.adjoin_finite_rank = 1
          omega)
      refine eq_top_iff.2 fun y _ => ?_
      have hy : y ∈ (⊥ : IntermediateField algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω) := hb ▸ IntermediateField.mem_top
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
      exact a.2
    have := bound_is_zero_when_field_is_generated htop
    omega
  set R : divisibility_by_linear_factor algebraic_closure_Q_galois_stabilizer_arithmetic Ω := finsupp_valuation algebraic_closure_Q_galois_stabilizer_arithmetic t + (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ + I with hR
  have h_submodule_base_change_2 : ∀ Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, Q.analytic_order t < 0 → R Q = 0 := by
    intro Q hQ
    have height_of_finite_family_nonneg : t ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.analytic_order] at hQ
    obtain ⟨-, h3⟩ := valuation_shift_nonzero_and_val Q height_of_finite_family_nonneg (Int.cast_ne_zero.2 hQ.ne)
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, eq_char_p_frobenius_coefficients hsep, valuation_via_derivation, h3,
      show (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ Q = (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t Q)⁻ from rfl, valuation_of_element, negPart_eq_neg.2 hQ.le, h_matrix_inverse, if_pos hQ]
    ring
  have h_submodule_pos : ∀ (Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic), 0 < Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) →
      R Q = Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) - 1 := by
    intro Q b hQ
    have height_eq_one_when_in_ring : 0 ≤ Q.analytic_order t := by
      rw [place_type_measure_minkowski_constructions.height_nonneg_iff_valuation_le_one]
      have := ((Q.valuation_of_over_prime_positive (htne b)).1 hQ).le
      rw [← sub_add_cancel t (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b)]
      exact Q.1.map_add_le this (valuation_unit_bound_valuation_derivation_degree Q b)
    obtain ⟨-, h3⟩ := valuation_shift_nonzero_and_val Q (htne b) (Int.cast_ne_zero.2 hQ.ne')
    have hd : dual_derivation algebraic_closure_Q_galois_stabilizer_arithmetic Q.u (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) = dual_derivation algebraic_closure_Q_galois_stabilizer_arithmetic Q.u t := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    rw [hR, Finsupp.add_apply, Finsupp.add_apply, eq_char_p_frobenius_coefficients hsep, valuation_via_derivation, ← hd, h3,
      show (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t)⁻ Q = (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic t Q)⁻ from rfl, valuation_of_element, negPart_eq_zero.2 height_eq_one_when_in_ring, h_matrix_inverse, if_neg (not_lt.2 height_eq_one_when_in_ring)]
    ring
  have h_sign_order_bounds : R.degree = 2 * (g : ℤ) - 2 + curry_pair.adjoin_finite_rank + n := by
    rw [hR, map_add, map_add, (minimal_polynomial_degree_and_separability hsep).1, transcendental_negative_degree curry_pair.transcendental, hgg, hId]
    rfl
  have hfin : ∀ Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, 0 ≤ Q.analytic_order t → 0 < Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (Q.ev t)) := fun Q hQ =>
    (Q.valuation_of_over_prime_positive (htne _)).2 (Q.valuation_sub_algebra_map_lt_one ((Q.height_nonneg_iff_valuation_le_one t).1 hQ))
  have h_diff_det_hyp : ∀ (Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic), 2 ≤ Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) →
      b ∈ S ∧ Q.1 (curry_pair.d s) = exp (Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) - 1) := by
    intro Q b hQ
    have over_field : curry_pair.Over Q b (Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b)).toNat := by
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), Q.v_as_polynomial_in_V (htne b)]
    have h2 : 2 ≤ (Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b)).toNat := by omega
    refine ⟨hS Q b _ over_field h2, ?_⟩
    have boolean_component_weight := h_pred_trace_3.2.2 Q b _ over_field h2
    rwa [Int.toNat_of_nonneg (by omega)] at boolean_component_weight
  let T : algebraic_closure_Q_galois_stabilizer_arithmetic → Finset (place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω) := fun b => (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))⁺.support
  have hT : ∀ b Q, Q ∈ T b ↔ 0 < Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) := by
    intro b Q
    simp only [T, Finsupp.mem_support_iff,
      show ∀ f : divisibility_by_linear_factor algebraic_closure_Q_galois_stabilizer_arithmetic Ω, f⁺ Q = (f Q)⁺ from fun _ => rfl, valuation_of_element]
    rw [Ne, posPart_eq_zero, not_le]
  have hTcard : ∀ b, (T b).card ≤ curry_pair.adjoin_finite_rank := by
    intro b
    have product_valuation_bound_relation_valuation_construction : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) := fun h =>
      curry_pair.transcendental (by simpa using h.add (isAlgebraic_algebraMap (R := algebraic_closure_Q_galois_stabilizer_arithmetic) (A := Ω) b))
    have hadj : algebraic_closure_Q_galois_stabilizer_arithmetic⟮t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b⟯ = algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.2
        (sub_mem (mem_adjoin_simple_self _ _) (IntermediateField.algebraMap_mem _ _)))
      (IntermediateField.adjoin_simple_le_iff.2 (by
        simpa using add_mem (mem_adjoin_simple_self algebraic_closure_Q_galois_stabilizer_arithmetic (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))
          (IntermediateField.algebraMap_mem algebraic_closure_Q_galois_stabilizer_arithmetic⟮t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b⟯ b)))
    have total_coeff_degree := transcendental_positive_degree product_valuation_bound_relation_valuation_construction
    rw [hadj, Finsupp.degree_apply] at total_coeff_degree
    have h1 : (T b).card • (1 : ℤ) ≤ ∑ Q ∈ T b, (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))⁺ Q :=
      Finset.card_nsmul_le_sum _ _ _ fun Q hQ => by
        have h0 := Finsupp.mem_support_iff.1 hQ
        have h1 : 0 ≤ (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b))⁺ Q := posPart_nonneg (eqn_to_divisor algebraic_closure_Q_galois_stabilizer_arithmetic _ Q)
        omega
    have h2 : ((T b).card : ℤ) ≤ finrank algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω := by
      simpa using h1.trans total_coeff_degree.le
    exact_mod_cast h2
  let option_condition : Finset algebraic_closure_Q_galois_stabilizer_arithmetic := S.biUnion fun b => (T b).image fun Q => -Q.ev (curry_pair.d s)
  have ht_result : option_condition.card ≤ S.card * curry_pair.adjoin_finite_rank := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ curry_pair.adjoin_finite_rank fun b _ =>
      Finset.card_image_le.trans (hTcard b)).trans ?_)
    simp
  obtain ⟨l', exists_mem_not_mem, h_not_mem_2⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := option_condition) (t := (Finset.range (S.card * curry_pair.adjoin_finite_rank + 1)).image (Nat.cast : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic)) (by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 exists_mem_not_mem
  refine ⟨hn2, l, Nat.lt_succ_iff.1 (Finset.mem_range.1 hl), ?_⟩
  set x : Ω := (l : Ω) + curry_pair.d s with hx
  have cone_satisfaction : ∀ b ∈ S, ∀ Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω, 0 < Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) → ¬ Q.1 x < 1 := by
    intro b hb Q hQ hlt
    apply h_not_mem_2
    refine Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image.2 ⟨Q, (hT b Q).2 hQ, ?_⟩⟩
    have : Q.ev (curry_pair.d s) = -(l : algebraic_closure_Q_galois_stabilizer_arithmetic) := place_type_measure_minkowski_constructions.valuation_residue_unique Q (by
      convert hlt using 2
      rw [map_neg, map_natCast, hx]
      ring)
    rw [this, neg_neg]
  have h_submodule_bound_2 : ∀ (Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω) (b : algebraic_closure_Q_galois_stabilizer_arithmetic), 2 ≤ Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) →
      b ∈ S ∧ x ≠ 0 ∧ Q.analytic_order x = -(Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) - 1) := by
    intro Q b hQ
    obtain ⟨hb, boolean_component_weight⟩ := h_diff_det_hyp Q b hQ
    have hv1 : 1 < Q.1 (curry_pair.d s) := by
      rw [boolean_component_weight, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hlv : Q.1 (l : Ω) ≤ 1 := by simpa using valuation_unit_bound_valuation_derivation_degree Q (l : algebraic_closure_Q_galois_stabilizer_arithmetic)
    have hxv : Q.1 x = Q.1 (curry_pair.d s) := Q.1.map_add_eq_of_lt_right (hlv.trans_lt hv1)
    refine ⟨hb, fun h => ?_, by rw [place_type_measure_minkowski_constructions.analytic_order, hxv, boolean_component_weight, WithZero.log_exp]⟩
    rw [h, map_zero] at hxv
    exact (zero_lt_one.trans hv1).ne hxv
  intro A B hB hAB
  have := transcendental_restrict_scalars_finite_dim_applied hsep
  set m := adjoin_simple_to_algebraic_closure (k := algebraic_closure_Q_galois_stabilizer_arithmetic) t with hm
  set y := AdjoinSimple.gen algebraic_closure_Q_galois_stabilizer_arithmetic t with hy
  have hex : ∀ b : algebraic_closure_Q_galois_stabilizer_arithmetic, ∃ P : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯, P.analytic_order (y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ b) = 1 := fun b => by
    obtain ⟨P, ⟨-, hP⟩, -⟩ := property_of_element_c hsep b
    exact ⟨P, hP⟩
  choose P' hP' using hex
  have y_ne_zero : ∀ b, y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ b ≠ 0 := fun b h => by
    have := hP' b
    rw [h] at this
    simp [place_type_measure_minkowski_constructions.analytic_order] at this
  have hyv : ∀ b, (P' b).1 (y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ b) = exp (-1) := fun b => by
    rw [(P' b).v_as_polynomial_in_V (y_ne_zero b), hP' b]
  have hylt : ∀ b, (P' b).1 (y - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ b) < 1 := fun b =>
    ((P' b).valuation_of_over_prime_positive (y_ne_zero b)).1 (by rw [hP' b]; norm_num)
  have last_component_2 : ∀ b (Q : place_type_measure_minkowski_constructions algebraic_closure_Q_galois_stabilizer_arithmetic Ω), Q ∈ (m.mmap_fiber_finite (P' b)).toFinset ↔
      0 < Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b) := fun b Q =>
    (Set.Finite.mem_toFinset _).trans
      (truncated_statement_placeholder hsep b Q (P' b) (by rw [hP' b]; norm_num))
  have transition_matrix_existence : ∀ b, 0 ≤ m.push R (P' b) := fun b => by
    rw [push_decomposes_as_sum]
    refine Finset.sum_nonneg fun Q hQ => ?_
    have := (last_component_2 b Q).1 hQ
    rw [h_submodule_pos Q b this]
    omega
  have ideal_sheaf_order_eq_one : ∀ b ∈ S, (P' b).analytic_order (m.index_shift_fn x) ≤ -m.push R (P' b) := by
    intro b hb
    rw [norm_as_sum_over_fibers, push_decomposes_as_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have hQ' := (last_component_2 b Q).1 hQ
    rw [h_submodule_pos Q b hQ']
    rcases lt_or_ge 1 (Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω b)) with h | h
    · exact ((h_submodule_bound_2 Q b h).2.2).le
    · have hx0 : x ≠ 0 := fun h0 => cone_satisfaction b hb Q hQ' (by rw [h0, map_zero]; exact zero_lt_one)
      have : ¬ 0 < Q.analytic_order x := fun hpos => cone_satisfaction b hb Q hQ' ((Q.valuation_of_over_prime_positive hx0).1 hpos)
      omega
  have hx0 : x ≠ 0 := by
    have hpos : 0 < R.degree := by rw [h_sign_order_bounds]; omega
    rw [Finsupp.degree_apply] at hpos
    obtain ⟨Q, -, hQ⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ Q ∈ R.support, (0 : ℤ) < ∑ Q ∈ R.support, R Q)
    have height_of_finite_family_nonneg : 0 ≤ Q.analytic_order t := by
      by_contra h
      rw [h_submodule_base_change_2 Q (not_le.1 h)] at hQ
      exact lt_irrefl _ hQ
    have := h_submodule_pos Q (Q.ev t) (hfin Q height_of_finite_family_nonneg)
    exact (h_submodule_bound_2 Q (Q.ev t) (by omega)).2.1
  have hAB' : m.index_shift_fn x * aeval y B = aeval y A := by
    apply (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ Ω).injective
    rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply, hy,
      AdjoinSimple.algebraMap_gen]
    exact hAB
  have valuation_bound_submodule_2 : m.index_shift_fn x ≠ 0 := norm_ne_zero_x m hx0
  have hB0 : aeval y B ≠ 0 := fun h => hB ((transcendental_iff.1 (adjoin_simple_gen_transcendental_separable hsep).1) B h)
  have hdvd : ∀ b ∈ S, (X - C b) ^ (m.push R (P' b)).toNat ∣ B := by
    intro b hb
    refine valuation_root_multiplicity (hyv b) hB ?_
    have h_place_attained : (P' b).1 y ≤ 1 := by
      rw [← sub_add_cancel y (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic algebraic_closure_Q_galois_stabilizer_arithmetic⟮t⟯ b)]
      exact (P' b).1.map_add_le (hylt b).le (valuation_unit_bound_valuation_derivation_degree _ b)
    have hA : 0 ≤ (P' b).analytic_order (aeval y A) := ((P' b).height_nonneg_iff_valuation_le_one _).2 (valuation_polynomial_eval_bound_valuation_derivation_degree _ h_place_attained A)
    have h_poly_coeff_nonneg : aeval y A ≠ 0 := hAB' ▸ mul_ne_zero valuation_bound_submodule_2 hB0
    have hmul := (P' b).valuation_mul_valuation_padic_norm_relations valuation_bound_submodule_2 hB0
    rw [hAB'] at hmul
    have := ideal_sheaf_order_eq_one b hb
    rw [(P' b).v_as_polynomial_in_V hB0, WithZero.exp_le_exp, Int.toNat_of_nonneg (transition_matrix_existence b)]
    omega
  have hinj : Set.InjOn P' S := by
    intro b₁ _ b₂ _ h
    have e₁ : (P' b₁).ev y = b₁ := place_type_measure_minkowski_constructions.valuation_residue_unique _ (hylt b₁)
    have e₂ : (P' b₂).ev y = b₂ := place_type_measure_minkowski_constructions.valuation_residue_unique _ (hylt b₂)
    rw [← e₁, ← e₂, h]
  have hsupp : (m.push R).support ⊆ S.image P' := by
    intro P hP
    rw [Finsupp.mem_support_iff, push_decomposes_as_sum] at hP
    obtain ⟨Q, hQ, rational_submodule_ext⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP
    have height_of_finite_family_nonneg : 0 ≤ Q.analytic_order t := by
      by_contra h
      exact rational_submodule_ext (h_submodule_base_change_2 Q (not_le.1 h))
    have h1 := hfin Q height_of_finite_family_nonneg
    have h2 := h_submodule_pos Q _ h1
    have h3 : 2 ≤ Q.analytic_order (t - algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic Ω (Q.ev t)) := by omega
    have hres := (Set.Finite.mem_toFinset _).1 hQ
    refine Finset.mem_image.2 ⟨Q.ev t, (h_submodule_bound_2 Q _ h3).1, ?_⟩
    rw [← hres]
    exact ((truncated_statement_placeholder hsep (Q.ev t) Q (P' (Q.ev t)) (by rw [hP' _]; norm_num)).2 h1).symm
  have hsum : (m.push R).degree = ∑ b ∈ S, m.push R (P' b) := by
    rw [Finsupp.degree_apply, Finset.sum_subset hsupp fun P _ hP => Finsupp.notMem_support_iff.1 hP,
      Finset.sum_image hinj]
  have hle := root_multiplicity_degree_bound_height_bound_transcendence S (fun b => (m.push R (P' b)).toNat) hB hdvd
  have hcast : ∑ b ∈ S, ((m.push R (P' b)).toNat : ℤ) ≤ B.natDegree := by exact_mod_cast hle
  rw [Finset.sum_congr rfl fun b _ => Int.toNat_of_nonneg (transition_matrix_existence b), ← hsum, field_extension_with_base_equiv.push_preserves_degree,
    h_sign_order_bounds] at hcast
  omega

end bounded_height_framework.irreducibility_height_bounds
