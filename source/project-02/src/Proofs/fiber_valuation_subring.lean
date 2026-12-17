import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_result_section_2

open bounded_height_framework.V.extended_scheme_height_properties

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem monotone_in_set_fiber_properties_and_valuation_subring {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : tensor_exterior_power L K p m}
    (hω : is_expressible_over_set L p m S ω) : is_expressible_over_set L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem scaled_form_coefficient (m p : ℕ) (a f : K) (τ : Fin p → K) :
    line_chart m (a • kaehler_differential_wedge L p τ) f = omega_tprod L m τ (f * a ^ m) := by
  simp only [line_chart, omega_tprod]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => kaehler_differential_wedge L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem fiber_contains_base (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b)) :
    (X.local_deriv_bound b : Set K) ⊆ X.stalk_image_subring b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem fiber_antitone_ideal (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.local_deriv_bound b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.stalk_image_subring b q' ⊆ X.stalk_image_subring b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem fiber_point_membership {n : ℕ} (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.local_deriv_bound b))
    (z : Fin n → K) (hz : span_closed (X.stalk_image_subring b q) z = localization_set X b q) (i : Fin n) :
    z i ∈ X.stalk_image_subring b q := by
  have hmem : z i ∈ span_closed (X.stalk_image_subring b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact fiber_contains_base X b q (one_mem _)
      · exact fiber_contains_base X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem valuation_subring_property_fiber_properties_and_valuation_subring {p m : ℕ} (X : auxiliary_polynomial_system_height_bound_transcendence L K) (O : ValuationSubring K)
    {ω : tensor_exterior_power L K p m} (hω : is_expressible_over_set L p m (O : Set K) ω) :
    (delta_structure.empty X).is_integral_over_adjoin O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with hz_def
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [hz_def]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, kaehler_differential_wedge L p (z' a e) = kaehler_differential_wedge L p (z a e) := by
    intro a e
    simp only [kaehler_differential_wedge]
    congr 1
    funext i
    simp only [hz_def]
    split_ifs
    · rfl
    · simp
  have kernel_nonzero : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (kernel_nonzero a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem fiber_from_data {n p m : ℕ} (X : auxiliary_polynomial_system_height_bound_transcendence L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.local_deriv_bound b)) (z : Fin n → K)
    (ι : Fin (delta_structure.empty X).count → Option (Fin n))
    (ω : tensor_exterior_power L K p m) (block_sign_matrix : local_solution_data_height_valuation_transfer (delta_structure.empty X) b q z ι)
    (ht : tensor_representable_in_set (delta_structure.empty X) (X.stalk_image_subring b q) z ι ω) :
    is_expressible_over_set L p m (X.stalk_image_subring b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (delta_structure.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => fiber_point_membership X b q z block_sign_matrix.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end main_result_section_2

theorem main_result_section_2 : auxiliary_prop_4_main_implication := by
  intro h_intro_var_19 h_symplectic_invariance h_extra_hypothesis_4 extra_hypothesis h_hypothesis_2 h_fiber_count hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have kernel_nonzero : Nonempty (bounded_height_framework.V.extended_scheme_height_properties.auxiliary_polynomial_system_height_bound_transcendence L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := h_symplectic_invariance L K kernel_nonzero
  rw [(h_hypothesis_2 L K kernel_nonzero).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have nonvanishing_log_representation : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        integral_element_tensor_product O (line_chart m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_extra_hypothesis_4 L K X O hO
      exact (hLog L K p m O _).1 (main_result_section_2.monotone_in_set_fiber_properties_and_valuation_subring hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := h_fiber_count L K p m ω f kernel_nonzero hind nonvanishing_log_representation
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [main_result_section_2.scaled_form_coefficient] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := h_extra_hypothesis_4 L K X O hO
      rw [← main_result_section_2.scaled_form_coefficient]
      exact main_result_section_2.monotone_in_set_fiber_properties_and_valuation_subring hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have last_component_3 : (delta_structure.empty X).delta_solution_property m τ f :=
      ⟨hp, hind, fun i O hO => main_result_section_2.valuation_subring_property_fiber_properties_and_valuation_subring X O (hreg i O hO)⟩
    have htf := (extra_hypothesis L K X (delta_structure.empty X) n p m τ f (empty_extension_bound_holds h_intro_var_19 hn hX)).2 last_component_3
    refine ⟨p, m, bounded_height_framework.V.extended_scheme_height_properties.kaehler_differential_wedge L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, block_sign_matrix, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact main_result_section_2.monotone_in_set_fiber_properties_and_valuation_subring
      (main_result_section_2.fiber_antitone_ideal X b (q' := ⟨M, hM.isPrime⟩) hle)
      (main_result_section_2.fiber_from_data X b _ z ι _ block_sign_matrix ht)

end bounded_height_framework.schanuel_main
