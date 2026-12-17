module

public import Proofs.factorization_existence_prop
public import Proofs.cone_extension_relation
public import Proofs.poly_elimination_jacobian

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open cone_extension

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding

def nonunit_coeff_extract {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d : ℕ) : K :=
  if hj : d / (2 * G) < J then
    if hk : d % (2 * G) / 2 < f ⟨d / (2 * G), hj⟩ then
      if d % 2 = 0 then (v ⟨_, hj⟩ ⟨_, hk⟩).1 else (v ⟨_, hj⟩ ⟨_, hk⟩).2
    else 1
  else 1

lemma decode_pair_from_index_spec {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ)
    (v : (j : Fin J) → Fin (f j) → K × K) (d j : ℕ) (hj : j < J) (k : ℕ) (hk : k < f ⟨j, hj⟩)
    (h1 : d / (2 * G) = j) (h2 : d % (2 * G) / 2 = k) :
    nonunit_coeff_extract G J f v d = if d % 2 = 0 then (v ⟨j, hj⟩ ⟨k, hk⟩).1 else (v ⟨j, hj⟩ ⟨k, hk⟩).2 := by
  subst h1 h2
  simp only [nonunit_coeff_extract, hj, hk, dite_true]

lemma decode_pair_at_even_odd_indices {K : Type} [One K] (G J : ℕ) (f : Fin J → ℕ) (hf : ∀ j, f j ≤ G)
    (v : (j : Fin J) → Fin (f j) → K × K) (j : Fin J) (k : Fin (f j)) :
    nonunit_coeff_extract G J f v (2 * G * j + 2 * k) = (v j k).1 ∧
      nonunit_coeff_extract G J f v (2 * G * j + 2 * k + 1) = (v j k).2 := by
  have hk : (k : ℕ) < G := lt_of_lt_of_le k.2 (hf j)
  have hG : 0 < 2 * G := by omega
  have hd : ∀ e < 2, (2 * G * j + (2 * k + e)) / (2 * G) = j ∧
      (2 * G * j + (2 * k + e)) % (2 * G) / 2 = k ∧ (2 * G * j + (2 * k + e)) % 2 = e := by
    intro e he
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega), zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.add_comm, mul_assoc, Nat.add_mul_mod_self_left]
      omega
  obtain ⟨height_zero_one_bound, h_height_bound_17, sum_ne_zero⟩ := hd 0 (by norm_num)
  obtain ⟨hd_one_one, h12, h13⟩ := hd 1 (by norm_num)
  rw [Nat.add_zero] at height_zero_one_bound h_height_bound_17 sum_ne_zero
  rw [← Nat.add_assoc] at hd_one_one h12 h13
  constructor
  · rw [decode_pair_from_index_spec G J f v _ j j.2 k k.2 height_zero_one_bound h_height_bound_17]
    simp [sum_ne_zero]
  · rw [decode_pair_from_index_spec G J f v _ j j.2 k k.2 hd_one_one h12]
    simp [h13]

lemma index_bound_arithmetic {G J j m : ℕ} (hj : j < J) (hm : m ≤ G) : 2 * G * j + 2 * m ≤ 2 * G * J := by
  have h := Nat.mul_le_mul_left (2 * G) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at h
  omega

lemma exists_witness_list_with_property {α β : Type} (p : β → α → Bool) (Q : β → Prop) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true ∧ Q y) :
    ∃ Y_sum_component : List β, Y_sum_component.length = l.length ∧ (Y_sum_component.zip l).all (fun q => p q.1 q.2) = true ∧
      ∀ y ∈ Y_sum_component, Q y := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨y, hy, hQ⟩ := h x List.mem_cons_self
    obtain ⟨Y_sum_component, hlen, cubic_diophantine_bound_for_helper_fn, hQs⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    refine ⟨y :: Y_sum_component, by simp [hlen], by simp [hy, cubic_diophantine_bound_for_helper_fn], ?_⟩
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hQ
    · exact hQs z hz

lemma sections_cover_valuation_subring (hL : eval_ring_homomorphism_properties) {K : Type} [Field K] [CharZero K] (a B : ℕ)
    (ζ : ℕ → K) (lie_algebra_height_and_submodule : List (List ℕ)) (term_qmixkq : a ≤ B)
    (hpos : ∀ (i : ℕ) (hi : i < lie_algebra_height_and_submodule.length), ∀ m ∈ lie_algebra_height_and_submodule[i], a ≤ m ∧ m < B ∧ ζ m ≠ 0)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < lie_algebra_height_and_submodule.length), ∀ m ∈ lie_algebra_height_and_submodule[i], (ζ m)⁻¹ ∈ O) :
    ∀ ch ∈ lie_algebra_height_and_submodule.sections, ∃ c : signed_nat_list × signed_nat_list,
      (c.1.is_witness a && c.2.bounded_by_signed_list_polynomial_verification a ch && c.2.all fun m => m.2.any (a ≤ ·)) = true ∧
        eval_at_X (c.1.sub_2 c.2) ∈ supported ℤ (Set.Iio B) ∧
          aeval ζ (eval_at_X (c.1.sub_2 c.2)) = 0 := by
  intro ch hch
  have hF := List.mem_sections.1 hch
  have hlen : ch.length = lie_algebra_height_and_submodule.length := hF.length_eq
  have hmem : ∀ (i : ℕ) (hi : i < ch.length), ch[i] ∈ lie_algebra_height_and_submodule[i] := fun i hi => by
    simpa using hF.get hi (by omega)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ i ∈ ch, a ≤ i ∧ i < B := by
    intro i hi
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hi
    obtain ⟨h1, h2, -⟩ := hpos i' (by omega) _ (hmem i' hi')
    exact ⟨h1, h2⟩
  have hcov' : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ j : Fin ch.length, (ζ ch[j])⁻¹ ∈ O := by
    intro O hO
    obtain ⟨i, hi, h⟩ := hcov O hO
    exact ⟨⟨i, by omega⟩, h _ (hmem i (by omega))⟩
  have hxz : ∀ j : Fin ch.length, (ζ ch[j])⁻¹ * ζ ch[j] = 1 := fun j =>
    inv_mul_cancel₀ (hpos j (by omega) _ (hmem j j.2)).2.2
  obtain ⟨e, P, he, surj_witness, p_eq_maximal_ideal, hsupp, complex_sign_to_zmod2⟩ :=
    valuation_subring_polynomial_bound_cone_extension hL a B ζ ch homogeneous_poly_eval_bound_galois_valuation_analytic_structure term_qmixkq (fun j => (ζ ch[j])⁻¹) hxz hcov'
  exact ⟨(e, P), by simp [he, surj_witness, p_eq_maximal_ideal], hsupp, complex_sign_to_zmod2⟩

theorem property_implies_factorization : property_implies_factorization_def := by
  intro hL K _ _ a n ξ W hWs h_w_nonneg existence_of_differentiable_determinant_function fraction_surj J A hA
  classical
  have group_morphism_eq_of_hom_eq : ∀ j, ∃ C' : tale_chart_data (fun i : Fin a => ξ i) n, cone_extension_relation (A j) C' ∧
      ∀ t : Fin (a + n + 1), ∃ i j k, C'.x j * ξ t = C'.x i - C'.x k :=
    fun j => extend_cone_for_finitely_many_elements (A j) (fun t : Fin (a + n + 1) => ξ t)
  choose C morphism_witness h_choose_c using group_morphism_eq_of_hom_eq
  set G := Finset.univ.sup fun j => n + (C j).s with h_zero
  have hG : ∀ j, n + (C j).s ≤ G := fun j =>
    Finset.le_sup (f := fun j => n + (C j).s) (Finset.mem_univ j)
  set L := 2 * G * J with hessian_def
  set v : (j : Fin J) → Fin (n + (C j).s) → K × K := fun j k =>
    ((C j).x (finSumFinEquiv.symm k), ((C j).x (finSumFinEquiv.symm k))⁻¹) with boolean_component_weight
  set κ : ℕ → K := nonunit_coeff_extract G J (fun j => n + (C j).s) v with hκ
  set ζ : ℕ → K := fun t => if t ≤ a + n then ξ t else κ (t - (a + n + 1)) with hζ
  have zeta_eq_xi : ∀ t ≤ a + n, ζ t = ξ t := fun t ht => by simp [hζ, ht]
  have h_zeta_eq_kappa : ∀ d, ζ (a + n + 1 + d) = κ d := fun d => by
    have h : ¬ a + n + 1 + d ≤ a + n := by omega
    simp only [hζ, h, ite_false]
    congr 1
    omega
  have h_log_height_bound_11 : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = aeval ξ f := fun f hf =>
    aeval_eq_of_agree_on_support ζ ξ (fun t ht => zeta_eq_xi t (by simp only [Set.mem_Iio] at ht; omega))
      f hf
  have h_preimage_mem_3 : ∀ f ∈ supported ℤ (Set.Iio (a + n)), aeval ζ f = aeval ξ f := fun f hf =>
    h_log_height_bound_11 f (supported_mono (Set.Iio_subset_Iio (Nat.le_succ _)) hf)
  have fiber_sign_card_bound : ∀ (j : Fin J) (k : Fin (n + (C j).s)),
      ζ (a + n + 1 + 2 * G * j + 2 * k) = (C j).x (finSumFinEquiv.symm k) ∧
        ζ (a + n + 1 + 2 * G * j + 2 * k + 1) = ((C j).x (finSumFinEquiv.symm k))⁻¹ := by
    intro j k
    obtain ⟨h1, h2⟩ := decode_pair_at_even_odd_indices G J (fun j => n + (C j).s) hG v j k
    have e1 : a + n + 1 + 2 * G * j + 2 * k = a + n + 1 + (2 * G * j + 2 * k) := by ring
    have e2 : a + n + 1 + 2 * G * j + 2 * k + 1 = a + n + 1 + (2 * G * j + 2 * k + 1) := by ring
    rw [e2, e1, h_zeta_eq_kappa, h_zeta_eq_kappa]
    exact ⟨h1, h2⟩
  obtain ⟨power_of_two_bound_approximation_framework, s_comp_c_eq, term_tslpog⟩ := exists_bounded_vars_representative hL W (a + n + 1) [] fun i hi =>
    Or.inl (by simpa using mem_supported.1 hWs hi)
  choose D p hD hp norm_sum_pos h_prime_2 using fraction_surj
  set fr : List (signed_nat_list × signed_nat_list) :=
    List.ofFn fun d : Fin L => (extract_normalized_poly hL (D (κ d)), extract_normalized_poly hL (p (κ d))) with hfr
  have fr_length_eq_l : fr.length = L := List.length_ofFn
  have h_extract_eq : ∀ d : Fin fr.length, fr[d] = (extract_normalized_poly hL (D (κ d)), extract_normalized_poly hL (p (κ d))) :=
    fun d => by simp [hfr]
  have h_eval_at_x_eq : ∀ d : Fin fr.length, eval_at_X fr[d].1 = D (κ d) := fun d => by
    rw [h_extract_eq, normalized_poly_eval_recovers_f]
  have eval_at_x_eq_p_kappa : ∀ d : Fin fr.length, eval_at_X fr[d].2 = p (κ d) := fun d => by
    rw [h_extract_eq, normalized_poly_eval_recovers_f]
  have hD' : ∀ d : Fin fr.length, eval_at_X fr[d].1 ∈ supported ℤ (Set.Iio (a + n)) := fun d => by
    rw [h_eval_at_x_eq]; exact hD _
  have hp' : ∀ d : Fin fr.length, eval_at_X fr[d].2 ∈ supported ℤ (Set.Iio (a + n + 1)) :=
    fun d => by rw [eval_at_x_eq_p_kappa]; exact hp _
  have aeval_ne_zero_4 : ∀ d : Fin fr.length, aeval ζ (eval_at_X fr[d].1) ≠ 0 := fun d => by
    rw [h_eval_at_x_eq, h_preimage_mem_3 _ (hD _)]; exact norm_sum_pos _
  have h_all_d : ∀ d : Fin fr.length,
      aeval ζ (eval_at_X fr[d].1) * ζ (a + n + 1 + d) = aeval ζ (eval_at_X fr[d].2) := fun d => by
    rw [h_eval_at_x_eq, eval_at_x_eq_p_kappa, h_preimage_mem_3 _ (hD _), h_log_height_bound_11 _ (hp _), h_zeta_eq_kappa]
    exact h_prime_2 _
  have h_poly_eval_zero : aeval ζ (eval_at_X power_of_two_bound_approximation_framework) = 0 := by rw [s_comp_c_eq, h_log_height_bound_11 _ hWs]; exact h_w_nonneg
  have additive_surjective_kernel_lattice : ∀ f ∈ supported ℤ (Set.Iio (a + n + 1)), aeval ζ f = 0 → eval_at_X power_of_two_bound_approximation_framework ∣ f :=
    fun f hf h0 => by rw [s_comp_c_eq]; exact existence_of_differentiable_determinant_function f hf (by rw [← h_log_height_bound_11 f hf]; exact h0)
  have hy : ∀ i : Fin a, ζ i = (fun i : Fin a => ξ i) i := fun i => zeta_eq_xi i (by omega)
  have eventually_near_zero : ∀ j : Fin J, ∃ CC : config_clause_construction, CC.eval_term = (List.finRange (n + (C j).s)).map
        (fun k : Fin (n + (C j).s) => a + n + 1 + 2 * G * j + 2 * (k : ℕ)) ∧
      CC.degree_threshold_bound a (a + n) = true ∧ ∀ q ∈ CC.clauses_list,
        eval_at_X q ∈ supported ℤ (Set.Iio (a + n + 1 + 2 * G * j + 2 * (n + (C j).s))) ∧
          aeval ζ (eval_at_X q) = 0 := by
    intro j
    refine exists_vanishing_polynomial_extension hL a n (a + n + 1 + 2 * G * j) ζ _ hy (C j) (by omega) ?_ ?_ ?_
    · intro i
      rw [shift_on_right_sum_component]
      have := (fiber_sign_card_bound j (finSumFinEquiv i)).1
      rwa [Equiv.symm_apply_apply] at this
    · intro i
      rw [shift_on_right_sum_component]
      have := (fiber_sign_card_bound j (finSumFinEquiv i)).2
      rwa [Equiv.symm_apply_apply] at this
    · intro t
      rw [zeta_eq_xi t (by omega)]
      exact h_choose_c j t
  choose CC h_cc witness_d h_cc_prop using eventually_near_zero
  set lie_algebra_height_and_submodule : List (List ℕ) := (List.ofFn CC).map fun C => C.eval_term.map (· + 1) with h_local_bound_3
  have h_length_eq_j : lie_algebra_height_and_submodule.length = J := by simp [h_local_bound_3]
  have h_length_bound_2 : ∀ (i : ℕ) (hi : i < lie_algebra_height_and_submodule.length), ∀ m ∈ lie_algebra_height_and_submodule[i],
      ∃ k : Fin (n + (C ⟨i, h_length_eq_j ▸ hi⟩).s), m = a + n + 1 + 2 * G * i + 2 * k + 1 := by
    intro i hi m hm
    simp only [h_local_bound_3, List.getElem_map, List.getElem_ofFn, h_cc, List.map_map, List.mem_map,
      List.mem_finRange, true_and, Function.comp_apply] at hm
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, rfl⟩
  have h_lie_height : ∀ (i : ℕ) (hi : i < lie_algebra_height_and_submodule.length), ∀ m ∈ lie_algebra_height_and_submodule[i],
      a ≤ m ∧ m < a + n + 1 + fr.length ∧ ζ m ≠ 0 := by
    intro i hi m hm
    obtain ⟨k, rfl⟩ := h_length_bound_2 i hi m hm
    have h1 := index_bound_arithmetic (G := G) (h_length_eq_j ▸ hi) (hG ⟨i, h_length_eq_j ▸ hi⟩)
    have h2 := k.2
    have h3 := (fiber_sign_card_bound ⟨i, h_length_eq_j ▸ hi⟩ k).2
    refine ⟨by omega, by rw [fr_length_eq_l]; omega, ?_⟩
    rw [h3]
    exact inv_ne_zero ((C _).ne _)
  have valuation_subring_contains : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) →
      ∃ (i : ℕ) (hi : i < lie_algebra_height_and_submodule.length), ∀ m ∈ lie_algebra_height_and_submodule[i], (ζ m)⁻¹ ∈ O := by
    intro O hO
    have h_comap_bound : ∀ c ∈ gen (fun i : Fin a => ξ i), c ∈ O := by
      have : (fun i : Fin a => ζ i) = fun i : Fin a => ξ i := funext hy
      rwa [this] at hO
    obtain ⟨ring_int_embedding, hj0⟩ := hA O h_comap_bound
    have hC := (morphism_witness ring_int_embedding).2 O h_comap_bound hj0
    refine ⟨ring_int_embedding, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := h_length_bound_2 ring_int_embedding (by omega) m hm
    rw [(fiber_sign_card_bound ⟨ring_int_embedding, by omega⟩ k).2, inv_inv]
    exact hC _
  have h_forall_j_2 := sections_cover_valuation_subring hL a (a + n + 1 + fr.length) ζ lie_algebra_height_and_submodule (by omega) h_lie_height valuation_subring_contains
  obtain ⟨opaque_theorem_18, h_witness_property, h_witness_prop_2, h_witness_list⟩ := exists_witness_list_with_property
    (fun (c : signed_nat_list × signed_nat_list) (ch : List ℕ) =>
      c.1.is_witness a && c.2.bounded_by_signed_list_polynomial_verification a ch && c.2.all fun m => m.2.any (a ≤ ·))
    (fun c => eval_at_X (c.1.sub_2 c.2) ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧
      aeval ζ (eval_at_X (c.1.sub_2 c.2)) = 0) lie_algebra_height_and_submodule.sections h_forall_j_2
  have h_clause_valid : ∀ q ∈ problem_type.clauses_list (power_of_two_bound_approximation_framework, fr, List.ofFn CC, opaque_theorem_18, []),
      eval_at_X q ∈ supported ℤ (Set.Iio (a + n + 1 + fr.length)) ∧ aeval ζ (eval_at_X q) = 0 := by
    intro q hq
    simp only [problem_type.clauses_list, List.mem_append, List.mem_flatMap, List.mem_ofFn,
      List.mem_map] at hq
    rcases hq with ⟨h_case_3, ⟨j, rfl⟩, q_pow_ne_zero⟩ | ⟨c, hc, rfl⟩
    · obtain ⟨h1, h2⟩ := h_cc_prop j q q_pow_ne_zero
      refine ⟨supported_mono (Set.Iio_subset_Iio ?_) h1, h2⟩
      have := index_bound_arithmetic (G := G) j.2 (hG j)
      rw [fr_length_eq_l]
      omega
    · exact h_witness_list c hc
  obtain ⟨h_21, gaussian_transform, h_gaussian_choice⟩ := list_choice_exists_cone_extension
    (fun (cert : signed_nat_list × List signed_nat_list) q => cert.1.is_witness (a + n) &&
      ((cert.1.mul q).sub_2
        (signed_nat_list.mul_polynomials_signed_list_polynomial_verification cert.2 (problem_type.equations (power_of_two_bound_approximation_framework, fr, [], [], []) (a + n)))).is_valid_partition)
    (problem_type.clauses_list (power_of_two_bound_approximation_framework, fr, List.ofFn CC, opaque_theorem_18, [])) fun q hq => by
      obtain ⟨h1, h2⟩ := h_clause_valid q hq
      obtain ⟨cert, hc1, norm_inv_two_complex_le_one⟩ := nullstellensatz_certificate hL (a + n) ζ power_of_two_bound_approximation_framework fr hD' hp' aeval_ne_zero_4 h_poly_eval_zero h_all_d additive_surjective_kernel_lattice
        q h1 h2
      exact ⟨cert, by simp [hc1, norm_inv_two_complex_le_one]⟩
  refine ⟨(power_of_two_bound_approximation_framework, fr, List.ofFn CC, opaque_theorem_18, h_21), s_comp_c_eq, ?_⟩
  simp only [problem_type.check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨term_tslpog, ?_⟩, ?_⟩, h_witness_property⟩, h_witness_prop_2⟩, gaussian_transform⟩, h_gaussian_choice⟩
  · rw [List.all_eq_true]
    intro d hd
    obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hd
    simp only [Bool.and_eq_true]
    refine ⟨?_, normalized_poly_vars_bounded hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hp _) hi)⟩
    simp only [signed_nat_list.is_witness, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨normalized_poly_vars_bounded hL _ _ _ fun i hi => Or.inl (by simpa using mem_supported.1 (hD _) hi), ?_⟩
    have : ¬ (extract_normalized_poly hL (D (κ d))).is_valid_partition = true := by
      rw [eq_zero_iff_2 hL, normalized_poly_eval_recovers_f]
      intro h0
      exact norm_sum_pos _ (by rw [h0, map_zero])
    simpa using this
  · rw [List.all_eq_true]
    intro C' hC'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hC'
    exact witness_d j


end bounded_height_framework.V.extended_scheme_height_properties
