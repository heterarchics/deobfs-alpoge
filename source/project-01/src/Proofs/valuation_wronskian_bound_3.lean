import Proofs.k_data_frame_bundle
import Proofs.transcendence_basis_transfer_3
set_option autoImplicit false

namespace ideal_saturation_main_theorems.K.ideal_dimension_formula
open Matrix IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem lift_fraction_ring (A : Subalgebra k E) (e : E) (eA : e ∈ A) (e0 : e ≠ 0) (T : Set E) (hT : ∀ t ∈ T, e * t ∈ A) (top : adjoin k T = ⊤) :
    IsFractionRing A E := by
  have h : ∀ x ∈ adjoin k T, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    induction hx using adjoin_induction with
    | mem t ht => exact ⟨e * t, hT t ht, e, eA, e0, (mul_div_cancel_left₀ t e0).symm⟩
    | algebraMap c => exact ⟨_, A.algebraMap_mem c, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, index_three, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_eq2, rfl⟩ := hy
      exact ⟨_, add_mem (mul_mem ha hb') (mul_mem hb ha'), _, mul_mem hb hb', mul_ne_zero index_three h_eq2, div_add_div _ _ index_three h_eq2⟩
    | inv x _ hx =>
      obtain ⟨a, ha, b, hb, index_three, rfl⟩ := hx
      by_cases a0 : a = 0
      · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [a0]⟩
      · exact ⟨b, hb, a, ha, a0, inv_div _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, b, hb, index_three, rfl⟩ := hx
      obtain ⟨a', ha', b', hb', h_eq2, rfl⟩ := hy
      exact ⟨_, mul_mem ha ha', _, mul_mem hb hb', mul_ne_zero index_three h_eq2, div_mul_div_comm _ _ _ _⟩
  refine IsFractionRing.of_field A E fun x => ?_
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h x (top ▸ mem_top)
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

structure auxiliary_sequence_data (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)) : Prop where
  height_data_distance : ∀ O ∈ 𝓛, derivation_on_ideal_derivation_extension_algebraic k O ∧ ∀ a ∈ A, a ∈ O
  fin : ∀ f, {O ∈ 𝓛 | f ∉ O}.Finite
  keep : ∀ δ : Derivation k E E, (∀ a ∈ A, δ a ∈ A) → ∀ O ∈ 𝓛, ∀ a ∈ O, δ a ∈ O
  adjoint_kernel_orthogonality : ∀ q, (∀ O ∈ 𝓛, q ∈ O) → ∀ O : ValuationSubring E, (∀ a ∈ A, a ∈ O) → q ∈ O

theorem auxiliary_sequence_data.derivation_bad_locus_finite {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (h : auxiliary_sequence_data A 𝓛) (fg : A.FG) (fr : IsFractionRing A E)
    (δ : Derivation k E E) : {O ∈ 𝓛 | ¬ good_matrix_predicate δ O univ}.Finite := by
  obtain ⟨s, hs⟩ := fg
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s fun x => δ x
  have c0 : ((c : A) : E) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero c.2 (Subtype.ext h0)
  have h1 : ∀ a ∈ A, (((c : A) : E) • δ) a ∈ A := by
    intro a ha
    have ha' : a ∈ Algebra.adjoin k (s : Set E) := hs.symm ▸ ha
    clear ha
    induction ha' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hc x hx
      have e : (((c : A) : E) • δ) x = (b : E) := hb.symm
      rw [e]; exact b.2
    | algebraMap r => rw [Derivation.map_algebraMap]; exact A.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y max_valuation my hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem (hs ▸ max_valuation) hy) (mul_mem (hs ▸ my) hx)
  refine (h.fin ((c : A) : E)⁻¹).subset fun O hO => ⟨hO.1, fun hi => hO.2 fun a _ ha => ?_⟩
  have h2 := mul_mem hi (h.keep _ h1 O hO.1 a ha)
  rwa [Derivation.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c0] at h2

theorem wronskian_of_derivations_is_one (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) :
    O.valuation (wronskian_2x2 D u) ≤ 1 :=
  wronskian_valuation_bound_derivation_valuation_bounds_6 u fun _ => Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _)

theorem wronskian_valuation_refined_bound (D : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (h : ∀ a b, D a (u b) ∈ O) (i : Fin n)
    (γ : O.ValueGroup) (hi : ∀ a, O.valuation (D a (u i)) ≤ γ) : O.valuation (wronskian_2x2 D u) ≤ γ :=
  wronskian_valuation_bound_derivation_valuation_bounds_6 u fun τ => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun _ _ => (O.valuation_le_one_iff _).2 (h _ _))).trans (hi _)

theorem base_to_add_hom [CharZero k] (O : ValuationSubring E) (hO : derivation_on_ideal_derivation_extension_algebraic k O) (δ : Derivation k E E) (hδ : ∀ a ∈ O, δ a ∈ O) (e : E) (e0 : e ≠ 0)
    (e1 : O.valuation e < 1) (he : δ e / e ∈ O) (x : E) (hx : O.valuation x < 1) : O.valuation (δ x) < 1 := by
  have := hO.1
  have := mv_poly_zero_coeff k E
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e_maps_into_O : e ∈ O := (O.valuation_le_one_iff e).1 e1.le
  have mem_valuation_subring : x ∈ O := (O.valuation_le_one_iff x).1 hx.le
  have p1 : O.valuation (p : E) < 1 := (O.valuation_lt_one_iff p).1 (by
    rw [hp.maximalIdeal_eq]; exact Ideal.mem_span_singleton_self p)
  have p0 : (p : E) ≠ 0 := fun h => hp.ne_zero (Subtype.ext h)
  obtain ⟨a, ε, hε⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := (⟨e, e_maps_into_O⟩ : O)) (fun h => e0 (congrArg Subtype.val h)) hp
  have h1 : e = ((ε : O) : E) * (p : E) ^ a := congrArg Subtype.val hε
  have h2 : ((ε : O) : E) * ((ε⁻¹ : Oˣ) : O) = 1 := congrArg Subtype.val ε.mul_inv
  have ε0 : ((ε : O) : E) ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h3 : ((ε : O) : E)⁻¹ ∈ O := by rw [inv_eq_of_mul_eq_one_right h2]; exact Subtype.prop _
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
    rcases a with _ | b
    · rw [h1, pow_zero, mul_one, O.valuation_unit] at e1
      exact absurd e1 (lt_irrefl _)
    · exact ⟨b, rfl⟩
  have index_three : ((b : E) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
  have h4 : ((b : E) + 1)⁻¹ ∈ O := by simpa using hO.2 ((b : k) + 1)⁻¹
  have h5 : δ p = p * (((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹)) := by
    rw [h1, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have reduction_coordinate_height_dichotomy := mul_mem h4 (sub_mem he (mul_mem (hδ _ (ε : O).2) h3))
  generalize ((b : E) + 1)⁻¹ * (δ e / e - δ ((ε : O) : E) * ((ε : O) : E)⁻¹) = r at h5 reduction_coordinate_height_dichotomy
  have h7 : (⟨x, mem_valuation_subring⟩ : O) ∈ Ideal.span {p} := hp.maximalIdeal_eq ▸ (O.valuation_lt_one_iff ⟨x, mem_valuation_subring⟩).2 hx
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h7
  have z_sub_x_ne_zero : x = (p : E) * c := congrArg Subtype.val hc
  have h_sub_ne_zero : δ x = p * (δ c + c * r) := by rw [z_sub_x_ne_zero, Derivation.leibniz, h5, smul_eq_mul, smul_eq_mul]; ring
  rw [h_sub_ne_zero, map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (add_mem (hδ _ c.2) (mul_mem c.2 reduction_coordinate_height_dichotomy)))).trans_lt p1

variable [CharZero k] {z : Fin n → E} {D : Fin n → Derivation k E E}

theorem subgroup_closure_from_finite_rank (F : tangent_space_structure z D) (D' : Fin n → Derivation k E E) (u : Fin n → E) : wronskian_2x2 D' u = wronskian_2x2 D' z * wronskian_2x2 D u := by
  have := F.adjoin_separable
  exact wronskian_jacobian_factorization F.dual (AlgHom.id k E) D' u

theorem algebraic_elements_are_base (F : tangent_space_structure z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (h : ∀ b, ∀ a ∈ O, D' b a ∈ O) {M : ℕ} {g : E}
    (hg : tale_point_data D O M g 1) : g * wronskian_2x2 D' z ^ M ∈ O := by
  obtain ⟨u, hu, h1⟩ := hg
  have h2 := wronskian_of_derivations_is_one D' O u fun a b => h a _ (hu b)
  rw [subgroup_closure_from_finite_rank F, map_mul] at h2
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rw [one_mul] at h1
  refine (mul_le_mul' h1 le_rfl).trans ?_
  rw [← mul_pow, mul_comm]
  exact pow_le_one' h2 M

theorem wronskian_power_membership_generalized (F : tangent_space_structure z D) (D' : Fin n → Derivation k E E) (O : ValuationSubring E) (u : Fin n → E) (π : E) (pi_ne_zero_3 : π ≠ 0)
    (h_valuation_lt_one : O.valuation π ≤ 1) (h : O.valuation (wronskian_2x2 D' u) ≤ O.valuation π) {M s : ℕ} (hs : s ≤ M) {g : E}
    (hg : O.valuation (g * π ^ s) ≤ O.valuation (wronskian_2x2 D u) ^ M) : g * wronskian_2x2 D' z ^ M ∈ O := by
  have p0 : 0 < O.valuation π ^ M := pow_pos (O.valuation.pos_iff.2 pi_ne_zero_3) M
  rw [subgroup_closure_from_finite_rank F, map_mul] at h
  rw [map_mul, map_pow] at hg
  rw [← O.valuation_le_one_iff, map_mul, map_pow, ← mul_le_mul_iff_left₀ p0, one_mul]
  calc O.valuation g * O.valuation (wronskian_2x2 D' z) ^ M * O.valuation π ^ M
      = O.valuation (wronskian_2x2 D' z) ^ M * (O.valuation g * O.valuation π ^ M) := by rw [mul_comm (O.valuation g), mul_assoc]
    _ ≤ O.valuation (wronskian_2x2 D' z) ^ M * O.valuation (wronskian_2x2 D u) ^ M :=
        mul_le_mul' le_rfl ((mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' h_valuation_lt_one hs)).trans hg)
    _ ≤ O.valuation π ^ M := by rw [← mul_pow]; exact pow_le_pow_left' h M

theorem scaling_to_gamma (div_valuation_eq_one : derivation_valuation_dichotomy_derivation_approximation_framework) (F : tangent_space_structure z D) {A : Subalgebra k E} {𝓛 : Set (ValuationSubring E)} (c : auxiliary_sequence_data A 𝓛) (D' : Fin n → Derivation k E E)
    (hD : ∀ b, ∀ a ∈ A, D' b a ∈ A) (kronecker_delta_index : wronskian_2x2 D' z ≠ 0) (q : E)
    (hq : ∀ O ∈ 𝓛, ∀ (u : Fin n → E) i, transcendence_basis_special_element k O u i → proper_analytic_action_data O (u i) → q ∈ O) (O : ValuationSubring E) (hO : ∀ a ∈ A, a ∈ O) : q ∈ O := by
  refine c.adjoint_kernel_orthogonality q (fun O' h' => ?_) O hO
  rcases div_valuation_eq_one k E F.fg (Fin n) z D F O' (c.height_data_distance O' h').1 with h | ⟨u, i, h1, h2⟩
  · have := algebraic_elements_are_base F D' O' (fun b => c.keep _ (hD b) O' h') (h (q / wronskian_2x2 D' z))
    rwa [pow_one, div_mul_cancel₀ _ kronecker_delta_index] at this
  · exact hq O' h' u i h1 h2

omit [CharZero k] in
theorem condition_successor {O : ValuationSubring E} (h : ∀ a, tale_point_data D O 1 a 1) (M : ℕ) (g : E) : tale_point_data D O (M + 1) g 1 := by
  simpa using ((h 1).pow M).mul (h g)

theorem from_avg (o : k_data_bundle_structure) (ex : ∀ A : Subalgebra k E, A.FG → IsFractionRing A E → ∃ 𝓛, auxiliary_sequence_data A 𝓛) {q : ℕ} (y : Fin q → E)
    (μ : ValuationSubring E → ℕ) (F : tangent_space_structure z D) (orbit_action : good_tuple_definition k y μ) : ∃ 𝒜, set_valuation_condition D μ 𝒜 := by
  obtain ⟨q₁, P, A, z₁, D₁, hA, combined_param⟩ := o.finite_adjoin_covering k E (range y) (finite_range y) orbit_action.1
  obtain ⟨q₂, B, e, D₂, z₂, hB, tower_height_base⟩ := o.derivation_valuation_main_2 k E n z (range y) F.fg F.tb (finite_range y)
  obtain rfl : P = n := by
    obtain ⟨ν, -⟩ := combined_param ⊤ (fun _ => trivial) fun _ _ => trivial
    have := (hA ν).2.2.1.tb.cardinalMk_eq_trdeg.trans F.tb.cardinalMk_eq_trdeg.symm
    simpa using this
  have theta_composed_with_alpha : ∀ ν, IsFractionRing (A ν) E := fun ν =>
    lift_fraction_ring (A ν) 1 (one_mem _) one_ne_zero _ (fun t ht => by rw [one_mul]; exact (hA ν).2.1 ht) orbit_action.1
  have spec_inclusion_to_invertible_subalgebra : ∀ ν, IsFractionRing (B ν) E := fun ν => lift_fraction_ring (B ν) (e ν) (hB ν).2.1 (hB ν).2.2.1 _ (hB ν).2.2.2.1 orbit_action.1
  choose is_anti_derivation h_witness_71 using fun ν => ex (A ν) (hA ν).1 (theta_composed_with_alpha ν)
  choose valuation_extension_obstruction h_log_le_2 using fun ν => ex (B ν) (hB ν).1 (spec_inclusion_to_invertible_subalgebra ν)
  have h_finite_prop : ∀ p : ValuationSubring E → Prop, (∀ ν, {O ∈ is_anti_derivation ν | p O}.Finite) → (∀ ν, {O ∈ valuation_extension_obstruction ν | p O}.Finite) →
      {O ∈ {O : ValuationSubring E | (∃ (u : Fin P → E) (i : Fin P), transcendence_basis_special_element k O u i ∧ proper_analytic_action_data O (u i)) ∧
        ((∃ ν, O ∈ is_anti_derivation ν) ∨ (∃ ν, O ∈ valuation_extension_obstruction ν) ∨ (¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0))} | p O}.Finite := by
    intro p h1 h2
    refine ((finite_iUnion h1).union ((finite_iUnion h2).union orbit_action.2.2)).subset ?_
    rintro O ⟨⟨-, ⟨ν, h⟩ | ⟨ν, h⟩ | h⟩, hp⟩
    · exact Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩)
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨ν, h, hp⟩))
    · exact Or.inr (Or.inr h)
  have kf : ∀ (A : Subalgebra k E) (𝓛 : Set (ValuationSubring E)), auxiliary_sequence_data A 𝓛 → A.FG → IsFractionRing A E →
      {O ∈ 𝓛 | ¬ ∀ j, good_matrix_predicate (D j) O univ}.Finite := fun A 𝓛 c fg fr =>
    (finite_iUnion fun j => c.derivation_bad_locus_finite fg fr (D j)).subset fun O hO => by
      obtain ⟨j, hj⟩ := not_forall.1 hO.2
      exact mem_iUnion.2 ⟨j, hO.1, hj⟩
  refine ⟨_, fun O hO => hO.1, fun f => h_finite_prop _ (fun ν => (h_witness_71 ν).fin f) fun ν => (h_log_le_2 ν).fin f,
    h_finite_prop _ (fun ν => kf _ _ (h_witness_71 ν) (hA ν).1 (theta_composed_with_alpha ν)) fun ν => kf _ _ (h_log_le_2 ν) (hB ν).1 (spec_inclusion_to_invertible_subalgebra ν), fun M g H => ?_⟩
  have one : ∀ (O : ValuationSubring E) (π : E), (∀ i, y i ∈ O) → g * π ^ (M - M ⌈/⌉ μ O) = g := fun O π h => by
    rw [orbit_action.2.1 O h, ceilDiv_one, Nat.sub_self, pow_zero, mul_one]
  have h_shift_le_2 : ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → ∀ π, proper_analytic_action_data O π → tale_point_data D O M (g * π ^ M) 1 := by
    intro O hO π hπ
    obtain ⟨ν, sub, -, dt⟩ := tower_height_base O hO.2
    have e1 : (Matrix.of fun b i => D₂ ν b (z₂ ν i) / z₂ ν i).det = (∏ i, z₂ ν i)⁻¹ * wronskian_2x2 (D₂ ν) (z₂ ν) := by
      rw [wronskian_2x2, ← Finset.prod_inv_distrib, ← Matrix.det_mul_row]
      exact congrArg _ (Matrix.ext fun b i => div_eq_inv_mul _ _)
    rw [e1, subgroup_closure_from_finite_rank F, map_mul, map_inv₀] at dt
    have e2 : O.valuation (wronskian_2x2 (D₂ ν) z * wronskian_2x2 D (z₂ ν)) = O.valuation (∏ i, z₂ ν i) := by
      rw [eq_inv_of_mul_eq_one_right dt, inv_inv]
    have phi_preserves_sum_condition : wronskian_2x2 (D₂ ν) z * wronskian_2x2 D (z₂ ν) ≠ 0 := fun h => by rw [h, map_zero, mul_zero] at dt; exact zero_ne_one dt
    have hq : g * wronskian_2x2 (D₂ ν) z ^ M ∈ O := by
      refine scaling_to_gamma o.div_valuation_eq_one F (h_log_le_2 ν) (D₂ ν) (fun b => ((hB ν).2.2.2.2 b).1) (left_ne_zero_of_mul phi_preserves_sum_condition) _ (fun O' h' u i h1 h2 => ?_) O sub
      have scalar_mul_filtration_step := fun b => (h_log_le_2 ν).keep _ ((hB ν).2.2.2.2 b).1 O' h'
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inr (Or.inl ⟨ν, h'⟩)⟩ (u i) h2
      obtain ⟨height_data_distance, pointwise_subset_of_family_eq⟩ := (h_log_le_2 ν).height_data_distance O' h'
      by_cases hy : ∀ i, y i ∈ O'
      · rw [one O' _ hy] at h3
        exact algebraic_elements_are_base F _ O' scalar_mul_filtration_step h3
      · obtain ⟨j, hj⟩ := not_forall.1 hy
        have h4 : O'.valuation (e ν) < 1 := by
          refine lt_of_le_of_ne ((O'.valuation_le_one_iff _).2 (pointwise_subset_of_family_eq _ (hB ν).2.1)) fun h => hj ?_
          have h5 := (O'.valuation_le_one_iff _).2 (pointwise_subset_of_family_eq _ ((hB ν).2.2.2.1 _ ⟨j, rfl⟩))
          rwa [map_mul, h, one_mul, O'.valuation_le_one_iff] at h5
        have reduction_coordinate_height_dichotomy := ((o.height_function_diameter_properties_from_analyticity k E F.fg (Fin P) z D F O' height_data_distance).2.1 u i _ _ _ h1 h2).1 h3
        rw [one_mul] at reduction_coordinate_height_dichotomy
        have valuation_subring_from_family := (o.valuation_extension_property_instance k E F.fg (Fin P) O' u i h1).2.1
        exact wronskian_power_membership_generalized F _ O' u (u i) h2.1 h2.2.1.le (wronskian_valuation_refined_bound _ O' u (fun a b => scalar_mul_filtration_step a _ (valuation_subring_from_family b)) i _ fun a => h2.2.2 _
          (base_to_add_hom O' height_data_distance _ (scalar_mul_filtration_step a) (e ν) (hB ν).2.2.1 h4 (pointwise_subset_of_family_eq _ ((hB ν).2.2.2.2 a).2) _ h2.2.1)) (Nat.sub_le _ _) reduction_coordinate_height_dichotomy
    rcases o.div_valuation_eq_one k E F.fg (Fin P) z D F O hO with h | ⟨u, i, h1, h2⟩
    · rcases M with _ | M
      · rw [pow_zero] at hq ⊢
        exact pred_zero_iff.2 ((O.valuation_le_one_iff _).2 hq)
      · exact condition_successor h M _
    · obtain ⟨⟨D', F', -⟩, -⟩ := o.main_result_6_2 k E F.fg (Fin P) u h1.1
      obtain ⟨-, valuation_subring_from_family, -, -, h3, -⟩ := o.valuation_extension_property_instance k E F.fg (Fin P) O u i h1
      have h4 := (h3 D' F' (z₂ ν)).1
      rw [subgroup_closure_from_finite_rank F' D] at e2 phi_preserves_sum_condition
      have ring_int_embedding : 0 < O.valuation (wronskian_2x2 D' (z₂ ν)) := O.valuation.pos_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul phi_preserves_sum_condition))
      rw [← map_prod, ← e2, map_mul, map_mul, map_mul, ← mul_assoc, mul_comm, mul_le_mul_iff_left₀ ring_int_embedding] at h4
      refine ⟨u, valuation_subring_from_family, ?_⟩
      have h5 := (O.valuation_le_one_iff _).2 hq
      rw [map_mul, map_pow] at h5 ⊢
      calc O.valuation g * O.valuation π ^ M ≤ O.valuation g * (O.valuation (wronskian_2x2 (D₂ ν) z) * O.valuation (wronskian_2x2 D u)) ^ M :=
            mul_le_mul' le_rfl (pow_le_pow_left' ((h2.2.2 π hπ.2.1).trans h4) M)
        _ = O.valuation g * O.valuation (wronskian_2x2 (D₂ ν) z) ^ M * O.valuation (wronskian_2x2 D u) ^ M := by rw [mul_pow, mul_assoc]
        _ ≤ 1 * O.valuation (wronskian_2x2 D u) ^ M := mul_le_mul' h5 le_rfl
  intro O hO π hπ
  by_cases hy : ∀ i, y i ∈ O
  · rw [one O π hy]
    obtain ⟨ν, sub⟩ := combined_param O hO.2 (range_subset_iff.2 hy)
    obtain ⟨-, y_coord, F', hz⟩ := hA ν
    have e1 : wronskian_2x2 (D₁ ν) z * wronskian_2x2 D (z₁ ν) = 1 := by
      rw [← subgroup_closure_from_finite_rank F, wronskian_2x2, ← Matrix.det_one (n := Fin P)]
      exact congrArg _ (Matrix.ext fun a b => by rw [Matrix.of_apply, F'.dual, Matrix.one_apply])
    have hq : g * wronskian_2x2 (D₁ ν) z ^ M ∈ O := by
      refine scaling_to_gamma o.div_valuation_eq_one F (h_witness_71 ν) (D₁ ν) (fun b => (hz b).2.2) (left_ne_zero_of_mul_eq_one e1) _ (fun O' h' u i h1 h2 => ?_) O
        fun a ha => sub ha
      have h3 := H O' ⟨⟨u, i, h1, h2⟩, Or.inl ⟨ν, h'⟩⟩ (u i) h2
      rw [one O' _ fun j => ((h_witness_71 ν).height_data_distance O' h').2 _ (y_coord ⟨j, rfl⟩)] at h3
      exact algebraic_elements_are_base F _ O' (fun b => (h_witness_71 ν).keep _ (hz b).2.2 O' h') h3
    refine ⟨z₁ ν, fun i => sub (hz i).1, ?_⟩
    have e2 : g = g * wronskian_2x2 (D₁ ν) z ^ M * wronskian_2x2 D (z₁ ν) ^ M := by rw [mul_assoc, ← mul_pow, e1, one_pow, mul_one]
    calc O.valuation g = O.valuation (g * wronskian_2x2 (D₁ ν) z ^ M) * O.valuation (wronskian_2x2 D (z₁ ν)) ^ M := by rw [← map_pow, ← map_mul, ← e2]
      _ ≤ _ := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
  · by_cases hμ : μ O = 0
    · have := h_shift_le_2 O hO π hπ
      simpa [hμ] using this
    · rcases o.div_valuation_eq_one k E F.fg (Fin P) z D F O hO with h | h
      · rcases M with _ | M
        · simpa using h_shift_le_2 O hO π hπ
        · exact condition_successor h M _
      · exact H O ⟨h, Or.inr (Or.inr ⟨hy, hμ⟩)⟩ π hπ

end ideal_saturation_main_theorems.K.ideal_dimension_formula
