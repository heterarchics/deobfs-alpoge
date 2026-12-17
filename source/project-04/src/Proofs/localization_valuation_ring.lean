import Proofs.cone_decomposition_fundamental
import Proofs.cone_system_products

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open adelic_structure
open main_multivariable_approximation (valuation_dominance_condition_main_multivariable_approximation)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def localization_at_prime_cone_fundamental_theory (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := subalgebra_localization_denominators A q
  mul_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
    rw [e]
    exact A.mul_mem h h'
  add_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x + x') = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * x') := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem s'.2 h) (A.mul_mem s.2 h')
  algebraMap_mem' r :=
    ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

private lemma elements_of_A_belong_to_localization {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ localization_at_prime_cone_fundamental_theory A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma valuation_subring_from_maximal_prime {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra kernel_nonzero
  have h_valuation_bound_12 : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) kernel_nonzero
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) h_valuation_bound_12
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def reindexing_equiv_with_distinguished_element {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma reindexing_sends_zero_to_distinguished {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : reindexing_equiv_with_distinguished_element i₀ 0 = i₀ := by
  simp [reindexing_equiv_with_distinguished_element]

private def normalized_generating_tuple {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : presentation_data_descent_data_frobenius_lifting k K where
  M := Fintype.card ι - 1
  x j := f (reindexing_equiv_with_distinguished_element i₀ j) / f i₀
  x_zero := by simp [reindexing_sends_zero_to_distinguished, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  adjoin_eq_top_3 := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(reindexing_equiv_with_distinguished_element i₀).symm i, by simp⟩

private lemma product_update_ratio {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma inverse_in_localization_cone_fundamental_theory {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ localization_at_prime_cone_fundamental_theory A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ localization_at_prime_cone_fundamental_theory A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have fatou_component : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd fatou_component (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem cone_main_implication_instance : cone_smooth_existence_from_independence_data := by
  intro hG k K _ _ _ _ n P ⟨W⟩ pred_trace hP hdom
  classical
  let V : Fin 7 → Finset K := ![Finset.univ.image W.x, (Finset.univ.image (P.w 0)).erase 0,
    (Finset.univ.image (P.w 1)).erase 0, (Finset.univ.image (P.w 2) ∪ Finset.univ.image (P.w 3)).erase 0,
    (Finset.univ.image (P.w 3)).erase 0, (Finset.univ.image (P.w 4)).erase 0,
    insert 1 ((Finset.univ.image (P.w 4)).erase 0)]
  have hV0 : ∀ s, ∀ t ∈ V s, t ≠ 0 := by
    intro s t ht
    fin_cases s <;> simp [V] at ht
    · obtain ⟨a, rfl⟩ := ht; exact W.x_ne a
    all_goals first | exact ht.1 | (rcases ht with rfl | ht; exacts [one_ne_zero, ht.1])
  have mem : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ j, P.w i j ≠ 0 → P.w i j ∈ V s := by
    intro i s h j hj
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [V, hj]
  have back : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)] →
      ∀ t ∈ V s, ∃ j, P.w i j = t := by
    intro i s h t ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V] at ht <;> exact ht.2
  have h_w_coverage : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have v6_element_cases : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have prepend_one_vector : (1 : K) ∈ V 6 := by simp [V]
  have kernel_nonzero : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, prepend_one_vector⟩
  have h_update_col : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have h_span_membership_3 : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (kernel_nonzero s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    h_update_col _ (Fintype.mem_piFinset.mpr fun s => (kernel_nonzero s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => h_span_membership_3 α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.adjoin_eq_top_3, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), h_update_col _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [product_update_ratio α₀ (h_span_membership_3 _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := normalized_generating_tuple (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := reindexing_equiv_with_distinguished_element (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let build_step_result : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if build_step_result (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if build_step_result (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      build_step_result (e (e.symm ⟨Function.update α 3 (P.w 3 j), h_update_col α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [build_step_result]
  obtain ⟨hp_result, log_three_nonneg⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.subalg_deriv_stability k K Y₀ n (Y₀.M + 1) 1 g pred_trace hhom
    ⟨e.symm ⟨_, h_update_col _ hα₀ 3 _ (mem 3 3 (by simp) hp_result log_three_nonneg)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, h_update_col _ hα₀ 3 _ (mem 3 3 (by simp) hp_result log_three_nonneg)⟩) using 1
      exact (hg _).trans (ite_eq_left (homogeneous_poly_eval_bound_galois_valuation_analytic_structure _ hα₀ hp_result log_three_nonneg))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, h_deformation, hgl, bound_monotone_exponent, h_equiv⟩ := hb q hq
  let S := localization_at_prime_cone_fundamental_theory (Y.invert_coordinate b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have h_beta_2 : ∀ s, β s ≠ 0 := h_span_membership_3 _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := elements_of_A_belong_to_localization (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have fiber_sign_card_bound : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, h_update_col β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      product_update_ratio β h_beta_2 s t] at h
  have weighted_monomial_function : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact fiber_sign_card_bound s _ (mem i s hi j h)
  obtain ⟨aeval_ring_hom_transcendence_composite_result, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨j_cusp_form_discriminant_decay, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨H1_pi_plus_terms_le_exp_T, h_witness_48⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨cp_log_q_times_H1_pi_le_q_times, log_4_le_3⟩ := back 4 5 (by simp) _ (hβ 5)
  have h_decomp_7 : P.w 3 H1_pi_plus_terms_le_exp_T ≠ 0 := h_witness_48 ▸ h_beta_2 4
  have h_lift_decomposition : P.w 4 (cp_log_q_times_H1_pi_le_q_times) ≠ 0 := log_4_le_3 ▸ h_beta_2 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have h_ratio_in_set : ∀ j, build_step_result (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (h_equiv j)
  have hD : P.w 3 H1_pi_plus_terms_le_exp_T / β 3 / m ∈ S := by
    have h := h_ratio_in_set _ (homogeneous_poly_eval_bound_galois_valuation_analytic_structure β (e b₀).2 H1_pi_plus_terms_le_exp_T h_decomp_7)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 H1_pi_plus_terms_le_exp_T), _⟩ / F (e b₀) = P.w 3 H1_pi_plus_terms_le_exp_T / β 3 from
      product_update_ratio β h_beta_2 3 _] at h
  have hbl : build_step_result (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 H1_pi_plus_terms_le_exp_T / β 3) ∈ S := by
    have h_upper_bound_9 : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp bound_monotone_exponent
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [build_step_result] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => fiber_sign_card_bound s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (h_span_membership_3 _ (e l).2 s) (h_beta_2 s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ h_span_membership_3 _ (e l).2 3
    have hu := S.mul_mem (weighted_monomial_function 3 4 (by simp) _ h_witness_48 j) hr
    have key : m / (P.w 3 H1_pi_plus_terms_le_exp_T / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 H1_pi_plus_terms_le_exp_T * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [h_beta_2 3]
    rw [key]
    exact S.mul_mem h_upper_bound_9 hu
  obtain ⟨q_times_H1_times_exp_le_H1_pi, exists_lift_with_decomposition, h_ratio_in_s_2, local_cont_diff_congruence, threshold_bound_indexing_construction⟩ : ∃ q_times_H1_times_exp_le_H1_pi, P.w 2 q_times_H1_times_exp_le_H1_pi ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 q_times_H1_times_exp_le_H1_pi ∈ S) ∧
      P.w 3 H1_pi_plus_terms_le_exp_T / P.w 2 q_times_H1_times_exp_le_H1_pi / m ∈ S ∧ m / (P.w 3 H1_pi_plus_terms_le_exp_T / P.w 2 q_times_H1_times_exp_le_H1_pi) ∈ S := by
    by_cases hB : ∃ ring_int_embedding, P.w 3 ring_int_embedding = β 3
    · obtain ⟨ring_int_embedding, hj0⟩ := hB
      obtain ⟨O, mult_to_add_valuation, h_prime_ideal_3, hOu⟩ := valuation_subring_from_maximal_prime (A := Y.invert_coordinate b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => mult_to_add_valuation _ ((Y.invert_coordinate b).algebraMap_mem c)
      obtain ⟨q_times_H1_times_exp_le_H1_pi, linear_le_tower⟩ := hdom H1_pi_plus_terms_le_exp_T O hk
      have exists_lift_with_decomposition : P.w 2 q_times_H1_times_exp_le_H1_pi ≠ 0 := by
        intro h
        rw [h, map_zero] at linear_le_tower
        exact h_decomp_7 ((Valuation.zero_iff _).mp (le_antisymm linear_le_tower zero_le))
      have h_c_le_beta : β 3 / P.w 3 H1_pi_plus_terms_le_exp_T ∈ S := by
        rw [← hj0]; exact weighted_monomial_function 3 4 (by simp) _ h_witness_48 ring_int_embedding
      have ht : P.w 2 q_times_H1_times_exp_le_H1_pi / P.w 3 H1_pi_plus_terms_le_exp_T ∈ S := by
        have h := S.mul_mem (fiber_sign_card_bound 3 _ (mem 2 3 (by simp) q_times_H1_times_exp_le_H1_pi exists_lift_with_decomposition)) h_c_le_beta
        rwa [show P.w 2 q_times_H1_times_exp_le_H1_pi / β 3 * (β 3 / P.w 3 H1_pi_plus_terms_le_exp_T) = P.w 2 q_times_H1_times_exp_le_H1_pi / P.w 3 H1_pi_plus_terms_le_exp_T by field_simp [h_beta_2 3]] at h
      have ht' : (P.w 2 q_times_H1_times_exp_le_H1_pi / P.w 3 H1_pi_plus_terms_le_exp_T)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ linear_le_tower zero_le
      have hc : P.w 3 H1_pi_plus_terms_le_exp_T / P.w 2 q_times_H1_times_exp_le_H1_pi ∈ S := by
        have h := inverse_in_localization_cone_fundamental_theory h_prime_ideal_3 hOu ht ht' (div_ne_zero exists_lift_with_decomposition h_decomp_7)
        rwa [inv_div] at h
      have h_witness_37 : 1 / m ∈ S := by
        have h := h_ratio_in_set b₀ (Finset.mem_image.mpr ⟨ring_int_embedding, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨q_times_H1_times_exp_le_H1_pi, exists_lift_with_decomposition, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (fiber_sign_card_bound 3 _ (mem 2 3 (by simp) j h)) h_c_le_beta) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 H1_pi_plus_terms_le_exp_T) * (P.w 3 H1_pi_plus_terms_le_exp_T / P.w 2 q_times_H1_times_exp_le_H1_pi) = P.w 2 j / P.w 2 q_times_H1_times_exp_le_H1_pi by
            field_simp [h_beta_2 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 H1_pi_plus_terms_le_exp_T / P.w 2 q_times_H1_times_exp_le_H1_pi) m]
        exact S.mul_mem hc h_witness_37
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨q_times_H1_times_exp_le_H1_pi, linear_le_tower⟩ := (h_w_coverage _ (hβ 3)).resolve_right hB
      refine ⟨q_times_H1_times_exp_le_H1_pi, linear_le_tower ▸ h_beta_2 3, weighted_monomial_function 2 3 (by simp) _ linear_le_tower, ?_, ?_⟩
      · rw [linear_le_tower]; exact hD
      · rw [linear_le_tower]; exact hU
  refine ⟨z, a, ![aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, h_deformation, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have sieve_nonzero_cond : distance_p1X_2L (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [distance_p1X_2L, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [sieve_nonzero_cond]
      simp
    · show _ ∈ S
      rw [sieve_nonzero_cond]
      simp
  · refine ⟨fun i => ?_, ?_, local_cont_diff_congruence, threshold_bound_indexing_construction⟩
    · fin_cases i
      · exact ⟨hj1 ▸ h_beta_2 1, weighted_monomial_function 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ h_beta_2 2, weighted_monomial_function 1 2 (by simp) _ hj2⟩
      · exact ⟨exists_lift_with_decomposition, h_ratio_in_s_2⟩
      · exact ⟨h_decomp_7, weighted_monomial_function 3 4 (by simp) _ h_witness_48⟩
      · exact ⟨h_lift_decomposition, weighted_monomial_function 4 5 (by simp) _ log_4_le_3⟩
    · show P.w 4 cp_log_q_times_H1_pi_le_q_times ∈ S ∨ (P.w 4 cp_log_q_times_H1_pi_le_q_times)⁻¹ ∈ S
      rcases v6_element_cases _ (hβ 6) with reduction_coordinate_height_dichotomy | ⟨p, hp⟩
      · left
        have h := fiber_sign_card_bound 6 _ (mem 4 6 (by simp) cp_log_q_times_H1_pi_le_q_times h_lift_decomposition)
        rwa [reduction_coordinate_height_dichotomy, div_one] at h
      · right
        have h := S.mul_mem (fiber_sign_card_bound 6 1 prepend_one_vector) (weighted_monomial_function 4 5 (by simp) _ log_4_le_3 p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 cp_log_q_times_H1_pi_le_q_times) = (P.w 4 cp_log_q_times_H1_pi_le_q_times)⁻¹ by field_simp [h_beta_2 6]] at h

end bounded_height_framework.height_bound_conjectures_2.Cone
