module
public import Proofs.product_entropy_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
open Finset Real NumberField IsDedekindDomain
open scoped Pointwise Classical

private lemma entropy_single_variable_formula {Ω α : Type} (s : Finset Ω) (V : Ω → α) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).entropy_of_map V = ∑ ω ∈ s, (Real.log #s - Real.log #{ω' ∈ s | V ω' = V ω}) / #s := by
  unfold finitely_supported_weighted_measure.entropy_of_map
  rw [Finset.sum_comp (fun x => (Real.log #s - Real.log #{ω' ∈ s | V ω' = x}) / #s) V]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
  have hpos : 0 < #{ω' ∈ s | V ω' = V ω} := Finset.card_pos.mpr ⟨ω, by simp [hω]⟩
  have hs : 0 < #s := Finset.card_pos.mpr ⟨ω, hω⟩
  have h_norm_sq_bound : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).measure_of_event (fun ω' => V ω' = V ω) = #{ω' ∈ s | V ω' = V ω} / #s := by
    simp [finitely_supported_weighted_measure.measure_of_event, finitely_supported_weighted_measure.uniformly_bounded_finite_collection, div_eq_mul_inv]
  rw [h_norm_sq_bound, nsmul_eq_mul, Real.negMulLog, Real.log_div (by positivity) (by positivity)]
  field_simp
  ring

private def fiber_cardinality_entropy_axioms_and_sumset_bounds {Ω β : Type} (s : Finset Ω) (Y : Ω → β) (ω : Ω) : ℕ := #{ω' ∈ s | Y ω' = Y ω}

private lemma conditional_entropy_formula_entropy_axioms_and_sumset_bounds {Ω α β : Type} (s : Finset Ω) (X : Ω → α) (Y : Ω → β) :
    (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).conditional_entropy_entropy_mutual_information_fundamentals X Y = (∑ ω ∈ s, (Real.log (fiber_cardinality_entropy_axioms_and_sumset_bounds s Y ω) -
      Real.log (fiber_cardinality_entropy_axioms_and_sumset_bounds s (fun ω => (X ω, Y ω)) ω))) / #s := by
  rw [finitely_supported_weighted_measure.conditional_entropy_entropy_mutual_information_fundamentals, entropy_single_variable_formula, entropy_single_variable_formula, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [fiber_cardinality_entropy_axioms_and_sumset_bounds]
  rw [div_sub_div_same, sub_sub_sub_cancel_left]
  convert rfl using 4
  congr 2
  ext
  simp only [Finset.mem_filter]

private lemma finite_measure_probability {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  have h : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  refine ⟨fun _ => by simp only [finitely_supported_weighted_measure.uniformly_bounded_finite_collection]; positivity, ?_⟩
  simp only [finitely_supported_weighted_measure.uniformly_bounded_finite_collection, Finset.sum_const, nsmul_eq_mul]
  field_simp

private lemma fiber_cardinality_bounded_count {Ω β : Type} (s : Finset Ω) (t : Finset β) (f : Ω → β)
    (hf : ∀ ω ∈ s, f ω ∈ t) {M : ℝ} (hM : 0 ≤ M) :
    (#{ω ∈ s | (fiber_cardinality_entropy_axioms_and_sumset_bounds s f ω : ℝ) ≤ M} : ℝ) ≤ #t * M := by
  set S := {ω ∈ s | (fiber_cardinality_entropy_axioms_and_sumset_bounds s f ω : ℝ) ≤ M} with h_s_def_3
  have hS : ∀ ω ∈ S, f ω ∈ t := fun ω hω => hf ω (Finset.mem_filter.mp hω).1
  rw [Finset.card_eq_sum_card_fiberwise hS, show (#t : ℝ) * M = ∑ _y ∈ t, M by simp]
  push_cast
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h : ∃ ω ∈ S, f ω = y
  · obtain ⟨ω, hω, rfl⟩ := h
    have hsub : {ω' ∈ S | f ω' = f ω} ⊆ {ω' ∈ s | f ω' = f ω} :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (Finset.mem_filter.mp hω).2
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simpa using hM

private lemma height_one_spectrum_entropy_formula {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))
    (B C : Finset K) (σ : galois_descent_data_galois_descent_heights K) (hC : (0 : K) ∉ C) :
    σ.ev_join_meet_defect P B C = (∑ ω ∈ σ.A' ×ˢ B ×ˢ C,
      (Real.log (fiber_cardinality_entropy_axioms_and_sumset_bounds (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, reduce_element P σ.n ω.1)) ω) +
        Real.log (fiber_cardinality_entropy_axioms_and_sumset_bounds (σ.A' ×ˢ B ×ˢ C)
          (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω) -
        Real.log #C - Real.log #B)) / #(σ.A' ×ˢ B ×ˢ C) := by
  rw [galois_descent_data_galois_descent_heights.ev_join_meet_defect, galois_descent_data_galois_descent_heights.C_measure_equals, conditional_entropy_formula_entropy_axioms_and_sumset_bounds, conditional_entropy_formula_entropy_axioms_and_sumset_bounds, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω hω => ?_
  obtain ⟨a₀, b₀, c₀⟩ := ω
  obtain ⟨ha, hb, hc⟩ : a₀ ∈ σ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
  have hc₀ : c₀ ≠ 0 := fun h => hC (h ▸ hc)
  have h1 : fiber_cardinality_entropy_axioms_and_sumset_bounds (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1, ω.1 + ω.2.1, reduce_element P σ.n ω.1)) (a₀, b₀, c₀) = #C := by
    unfold fiber_cardinality_entropy_axioms_and_sumset_bounds
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, -, hc'⟩, h₁, h₂, -⟩
      subst h₁
      exact ⟨rfl, add_left_cancel h₂, hc'⟩
    · rintro ⟨rfl, rfl, hc'⟩
      exact ⟨⟨ha, hb, hc'⟩, rfl, rfl, rfl⟩
  have h2 : fiber_cardinality_entropy_axioms_and_sumset_bounds (σ.A' ×ˢ B ×ˢ C)
      (fun ω => (ω.2.2, ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) (a₀, b₀, c₀) = #B := by
    unfold fiber_cardinality_entropy_axioms_and_sumset_bounds
    refine (congrArg Finset.card (?_ : _ = {a₀} ×ˢ B ×ˢ {c₀})).trans (by simp)
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨-, hb', -⟩, h₁, h₂, -, -⟩
      subst h₁
      exact ⟨mul_right_cancel₀ hc₀ h₂, hb', rfl⟩
    · rintro ⟨rfl, hb', rfl⟩
      exact ⟨⟨ha, hb', hc⟩, rfl, rfl, rfl, rfl⟩
  rw [h1, h2]
  ring

private lemma fiber_cardinality_product_decomposition {K : Type} [Field K] [NumberField K] (B C : Finset K) (σ : galois_descent_data_galois_descent_heights K)
    (ω : K × K × K) :
    fiber_cardinality_entropy_axioms_and_sumset_bounds (σ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 * ω.2.2, Quotient.mk σ.lam ω.1, Quotient.mk σ.mu ω.2.2)) ω =
      #B * σ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 := by
  have hq : ∀ (s : Setoid K) (x y : K), Quotient.mk s x = Quotient.mk s y ↔ s.r y x :=
    fun s x y => ⟨fun h => Setoid.symm (Quotient.exact h), fun h => Quotient.sound (Setoid.symm h)⟩
  unfold fiber_cardinality_entropy_axioms_and_sumset_bounds galois_descent_data_galois_descent_heights.fiber_count_sigma_approximation_and_partition
  rw [← Finset.card_product]
  refine Finset.card_nbij' (fun p => (p.2.1, p.1, p.2.2)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨a, b, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨h.1.2.1, ⟨⟨h.1.1, h.1.2.2⟩, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  · rintro ⟨b, a, c⟩ h
    simp only [mem_coe, mem_filter, mem_product, Prod.mk.injEq, hq] at h ⊢
    exact ⟨⟨h.2.1.1, h.1, h.2.1.2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma fiber_cardinality_at_least_one {Ω β : Type} {s : Finset Ω} (Y : Ω → β) {ω : Ω} (h : ω ∈ s) :
    1 ≤ fiber_cardinality_entropy_axioms_and_sumset_bounds s Y ω :=
  Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨h, rfl⟩⟩

private lemma fiber_cardinality_monotone_subset {Ω β γ : Type} {s t : Finset Ω} (hst : s ⊆ t) (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω → Z ω' = Z ω) : fiber_cardinality_entropy_axioms_and_sumset_bounds s Y ω ≤ fiber_cardinality_entropy_axioms_and_sumset_bounds t Z ω :=
  Finset.card_le_card fun ω' h_omega_ge_half => by
    rw [Finset.mem_filter] at h_omega_ge_half ⊢
    exact ⟨hst h_omega_ge_half.1, h ω' h_omega_ge_half.1 h_omega_ge_half.2⟩

private lemma finset_partition_eq_of_equiv {Ω β γ : Type} {s : Finset Ω} (Y : Ω → β) (Z : Ω → γ) (ω : Ω)
    (h : ∀ ω' ∈ s, Y ω' = Y ω ↔ Z ω' = Z ω) : fiber_cardinality_entropy_axioms_and_sumset_bounds s Y ω = fiber_cardinality_entropy_axioms_and_sumset_bounds s Z ω :=
  congrArg Finset.card (Finset.filter_congr h)

theorem fiber_card : noetherian_fiberwise_analysis := by
  unfold noetherian_fiberwise_analysis
  intro hE η κ R₀ K _ _ P A B C N n₀ h_setoid L hη eta_le_one_2 hκ h_softplus_cont_diff hR₀ hA hB hC h_poly_coeff_nonneg valuation_compat_3 hAN hBN h_c0_le_n hR hm h_mu_bound_2 hsum H_product_rule
    hres hL hdisj hcover h_sq_bound_3
  have prod_nonempty : (A ×ˢ B ×ˢ C).Nonempty := hA.product (hB.product hC)
  have card_pos_2 : (0 : ℝ) < #(A ×ˢ B ×ˢ C) := by exact_mod_cast prod_nonempty.card_pos
  have card_product_eq : (#(A ×ˢ B ×ˢ C) : ℝ) = #A * #B * #C := by simp [mul_assoc]
  have h_num_ne_zero : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have b_pos_x : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have c_pos : (0 : ℝ) < #C := by exact_mod_cast hC.card_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hA.card_pos.trans_le hAN
  have h_pos_n : (0 : ℝ) < N := by linarith
  set m := Real.log N with h_m_def
  have hκη : 0 < κ * η := mul_pos hκ hη
  have h_product_lower_bound : 60 ≤ κ * η * m := by rw [div_le_iff₀ hκη] at hm; linarith
  have hm0 : 0 < m := by have := div_pos (by norm_num : (0 : ℝ) < 60) hκη; linarith
  have h_mem_adjoin_4 : 0 < η * m := mul_pos hη hm0
  set T := Real.exp (η * m) / 10 with ht_def
  have hT : 0 < T := by positivity
  have h_log_abs_norm : Real.log T = η * m - Real.log 10 := by
    rw [ht_def, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
  have h_r_pos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀
  have h_21 : Real.log (10 * R₀) = Real.log 10 + Real.log R₀ := Real.log_mul (by norm_num) h_r_pos.ne'
  have h_log_pow_eq : 0 ≤ Real.log R₀ := Real.log_nonneg (by exact_mod_cast hR₀)
  set δ := η * m - Real.log (10 * R₀) with h_det_eq_7
  have hδ : 9 / 10 * (η * m) ≤ δ := by rw [h_det_eq_7]; linarith
  have h_delta_nonneg_2 : 0 < δ := by linarith
  have delta_in_t : δ ≤ Real.log T := by rw [h_log_abs_norm, h_det_eq_7, h_21]; linarith
  have neg_pow_three_inv : (N : ℝ) ^ (-η) = Real.exp (-(η * m)) := by
    rw [Real.rpow_def_of_pos h_pos_n]; congr 1; ring
  have hmem : ∀ ω ∈ A ×ˢ B ×ˢ C, ω.1 ∈ A ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := fun ω h => by simpa using h
  have htop : ∀ x y : K, Quotient.mk (⊤ : Setoid K) x = Quotient.mk ⊤ y := fun _ _ => Quotient.sound trivial
  obtain ⟨h_witness_58, exists_triple_func⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiber_cardinality_entropy_axioms_and_sumset_bounds (A ×ˢ B ×ˢ C) (fun ω => ω.1 + ω.2.1) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨h_f_2, f_witness⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiber_cardinality_entropy_axioms_and_sumset_bounds (A ×ˢ B ×ˢ C) (fun ω => ω.1 * ω.2.2) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨f_witness_2, function_exists⟩ : ∃ f : K × K × K → ℕ,
      ∀ ω, f ω = fiber_cardinality_entropy_axioms_and_sumset_bounds (A ×ˢ B ×ˢ C) (fun ω => (Quotient.mk h_setoid ω.2.2, ω.1 * ω.2.2)) ω := ⟨_, fun _ => rfl⟩
  obtain ⟨descent_height_fn, h_galois_descent⟩ : ∃ f : galois_descent_data_galois_descent_heights K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = fiber_cardinality_entropy_axioms_and_sumset_bounds (τ.A' ×ˢ B ×ˢ C) (fun ω => (ω.1 + ω.2.1, reduce_element P τ.n ω.1)) ω := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_galois_height, h_height_fn⟩ : ∃ f : galois_descent_data_galois_descent_heights K → K × K × K → ℕ, ∀ τ ω,
      f τ ω = fiber_cardinality_entropy_axioms_and_sumset_bounds (τ.A' ×ˢ B ×ˢ C)
        (fun ω => (ω.1 * ω.2.2, Quotient.mk τ.lam ω.1, Quotient.mk τ.mu ω.2.2)) ω := ⟨_, fun _ _ => rfl⟩
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ g : K × K × K → ℝ, ∑ ω ∈ A ×ˢ B ×ˢ C, g ω = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, g ω := by
    intro g
    have hU : A ×ˢ B ×ˢ C = L.biUnion fun τ => τ.A' ×ˢ B ×ˢ C := by
      ext ⟨a, b, c⟩
      simp only [mem_product, mem_biUnion]
      rw [← hcover, mem_biUnion]
      constructor
      · rintro ⟨⟨τ, hτ, ha⟩, hb, hc⟩
        exact ⟨τ, hτ, ha, hb, hc⟩
      · rintro ⟨τ, hτ, ha, hb, hc⟩
        exact ⟨⟨τ, hτ, ha⟩, hb, hc⟩
    rw [hU, Finset.sum_biUnion]
    intro τ hτ τ' hτ' kernel_nonzero
    exact Finset.disjoint_product.mpr (Or.inl (hdisj hτ hτ' kernel_nonzero))
  have hsub : ∀ τ ∈ L, τ.A' ×ˢ B ×ˢ C ⊆ A ×ˢ B ×ˢ C :=
    fun τ hτ => Finset.product_subset_product_left (hL τ hτ).1.1
  have det_function_exists : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ descent_height_fn τ ω ∧ descent_height_fn τ ω ≤ h_witness_58 ω := by
    intro τ hτ ω hω
    rw [h_galois_descent, exists_triple_func]
    exact ⟨fiber_cardinality_at_least_one _ hω, fiber_cardinality_monotone_subset (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have h_weight_bounds : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 1 ≤ h_galois_height τ ω ∧ h_galois_height τ ω ≤ h_f_2 ω := by
    intro τ hτ ω hω
    rw [h_height_fn, f_witness]
    exact ⟨fiber_cardinality_at_least_one _ hω, fiber_cardinality_monotone_subset (hsub τ hτ) _ _ ω fun ω' _ h => congrArg Prod.fst h⟩
  have h_forall_lt_length : ∀ τ ∈ L, τ.sigma_injective_on_A_prime P → ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, descent_height_fn τ ω ≤ #C := by
    intro τ hτ hd ω hω
    obtain ⟨a₀, b₀, c₀⟩ := ω
    obtain ⟨ha, hb, hc⟩ : a₀ ∈ τ.A' ∧ b₀ ∈ B ∧ c₀ ∈ C := by simpa using hω
    rw [h_galois_descent]
    unfold fiber_cardinality_entropy_axioms_and_sumset_bounds
    refine (Finset.card_le_card (?_ : _ ⊆ {a₀} ×ˢ {b₀} ×ˢ C)).trans (by simp)
    rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq] at h ⊢
    have h_idempotent_6 : a = a₀ := hd a h.1.1 a₀ ha h.2.2
    subst h_idempotent_6
    exact ⟨rfl, add_left_cancel h.2.1, h.1.2.2⟩
  have hrx : ∀ τ ∈ L, ∀ ω, h_galois_height τ ω = #B * τ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 := fun τ _ ω => by
    rw [h_height_fn, fiber_cardinality_product_decomposition]
  have hstart : (galois_descent_data_galois_descent_heights.sup_exponential_weight A n₀ h_setoid).ev_join_meet_defect P B C = (∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_witness_58 ω) +
      Real.log (f_witness_2 ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [height_one_spectrum_entropy_formula P B C _ valuation_compat_3]
    simp only [galois_descent_data_galois_descent_heights.sup_exponential_weight]
    congr 1
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [exists_triple_func, function_exists, finset_partition_eq_of_equiv (fun ω => (ω.1 + ω.2.1, reduce_element P n₀ ω.1)) (fun ω => ω.1 + ω.2.1) ω,
      finset_partition_eq_of_equiv (fun ω => (ω.1 * ω.2.2, Quotient.mk (⊤ : Setoid K) ω.1, Quotient.mk h_setoid ω.2.2))
        (fun ω => (Quotient.mk h_setoid ω.2.2, ω.1 * ω.2.2)) ω]
    · intro ω' _
      simp only [Prod.mk.injEq, htop ω'.1 ω.1, true_and]
      exact and_comm
    · intro ω' h_omega_ge_half
      simp only [Prod.mk.injEq, hres ω'.1 (hmem ω' h_omega_ge_half).1 ω.1 (hmem ω hω).1, and_true]
  have homogeneous_submodule_span : ∑ τ ∈ L, (#τ.A' / #A : ℝ) * τ.ev_join_meet_defect P B C = (∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      (Real.log (descent_height_fn τ ω) + Real.log (h_galois_height τ ω) - Real.log #C - Real.log #B)) / #(A ×ˢ B ×ˢ C) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    rw [height_one_spectrum_entropy_formula P B C τ valuation_compat_3]
    simp only [← h_galois_descent, ← h_height_fn]
    have hA' : (0 : ℝ) < #τ.A' := by exact_mod_cast (hL τ hτ).1.2.1.card_pos
    simp only [card_product, Nat.cast_mul]
    field_simp
  rw [conditional_entropy_formula_entropy_axioms_and_sumset_bounds] at h_mu_bound_2
  simp only [← f_witness, ← function_exists] at h_mu_bound_2
  have h_energy_eq : (galois_descent_data_galois_descent_heights.sup_exponential_weight A n₀ h_setoid).energy_functional P B C ≤ 6 * m := by
    have hP := finite_measure_probability prod_nonempty
    have hb : ∀ {α β : Type} (X : K × K × K → α) (Y : K × K × K → β) (t : Finset α) (M : ℝ),
        (∀ ω ∈ A ×ˢ B ×ˢ C, X ω ∈ t) → (#t : ℝ) ≤ M →
        (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)).conditional_entropy_entropy_mutual_information_fundamentals X Y ≤ Real.log M := by
      intro α β X Y t M hX hM
      obtain ⟨-, h1, h2, -⟩ := hE (finitely_supported_weighted_measure.uniformly_bounded_finite_collection (A ×ˢ B ×ˢ C)) X Y Y hP
      have hsub : (A ×ˢ B ×ˢ C).image X ⊆ t := by
        intro x hx
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
        exact hX ω hω
      have hpos : (0 : ℝ) < #((A ×ˢ B ×ˢ C).image X) := by exact_mod_cast (prod_nonempty.image X).card_pos
      refine h1.trans (h2.trans (Real.log_le_log hpos ?_))
      exact (by exact_mod_cast Finset.card_le_card hsub : (#((A ×ˢ B ×ˢ C).image X) : ℝ) ≤ #t).trans hM
    have eight_b_pn_bound : (#A : ℝ) ≤ N := by exact_mod_cast hAN
    have h_card_le_n_2 : (#B : ℝ) ≤ N := by exact_mod_cast hBN
    have h_field_bound : (#C : ℝ) ≤ N := by exact_mod_cast h_c0_le_n
    have hAC : (#(A * C) : ℝ) ≤ N * N := by
      calc (#(A * C) : ℝ) ≤ #A * #C := by exact_mod_cast Finset.card_mul_le
        _ ≤ N * N := by gcongr
    have h_log_mul : Real.log (N * N) = 2 * m := by rw [Real.log_mul h_pos_n.ne' h_pos_n.ne']; ring
    unfold galois_descent_data_galois_descent_heights.energy_functional galois_descent_data_galois_descent_heights.C_measure_equals
    simp only [galois_descent_data_galois_descent_heights.sup_exponential_weight]
    have t1 := hb (fun ω => ω.1) (fun ω => reduce_element P n₀ ω.1) A N (fun ω h => (hmem ω h).1) eight_b_pn_bound
    have t2 := hb (fun ω => ω.2.1) (fun ω => reduce_element P n₀ ω.2.1) B N (fun ω h => (hmem ω h).2.1) h_card_le_n_2
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := hb (fun ω => ω.1) (fun ω => Quotient.mk (⊤ : Setoid K) ω.1) A N (fun ω h => (hmem ω h).1) eight_b_pn_bound
    have symplectic_action_implies_matrix_en := hb (fun ω => ω.2.2) (fun ω => Quotient.mk h_setoid ω.2.2) C N (fun ω h => (hmem ω h).2.2) h_field_bound
    have height_decrease_and_nor_bound_conclusion := hb (fun ω => ω.1 * ω.2.2) (fun ω => Quotient.mk (Setoid.comap Prod.snd h_setoid) (ω.1, ω.2.2)) (A * C)
      (N * N) (fun ω h => Finset.mul_mem_mul (hmem ω h).1 (hmem ω h).2.2) hAC
    rw [h_log_mul] at height_decrease_and_nor_bound_conclusion
    linarith
  have m_sq_bound : (#{ω ∈ A ×ˢ B ×ˢ C | (h_witness_58 ω : ℝ) ≤ #C * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [exists_triple_func]
    refine (fiber_cardinality_bounded_count _ (A + B) _
      (fun ω hω => Finset.add_mem_add (hmem ω hω).1 (hmem ω hω).2.1) (by positivity)).trans ?_
    rw [card_product_eq]
    calc (#(A + B) : ℝ) * (#C * T) ≤ (#A * #B * (N : ℝ) ^ (-η)) * (#C * T) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [neg_pow_three_inv, ht_def]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_count_bound : (#{ω ∈ A ×ˢ B ×ˢ C | (h_f_2 ω : ℝ) ≤ #B * T} : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
    simp only [f_witness]
    refine (fiber_cardinality_bounded_count _ (A * C) _
      (fun ω hω => Finset.mul_mem_mul (hmem ω hω).1 (hmem ω hω).2.2) (by positivity)).trans ?_
    rw [card_product_eq]
    calc (#(A * C) : ℝ) * (#B * T) ≤ (#A * #C * (N : ℝ) ^ (-η)) * (#B * T) :=
          mul_le_mul_of_nonneg_right H_product_rule (by positivity)
      _ = #A * #B * #C * (Real.exp (-(η * m)) * Real.exp (η * m)) / 10 := by rw [neg_pow_three_inv, ht_def]; ring
      _ = #A * #B * #C / 10 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h_log_monotone : ∀ {x y : ℕ}, 1 ≤ x → x ≤ y → Real.log x ≤ Real.log y := fun hx hxy =>
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have he : ∀ τ ∈ L, ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω) ∧
      0 ≤ Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω) := fun τ hτ ω hω =>
    ⟨sub_nonneg.mpr (h_log_monotone (det_function_exists τ hτ ω hω).1 (det_function_exists τ hτ ω hω).2),
      sub_nonneg.mpr (h_log_monotone (h_weight_bounds τ hτ ω hω).1 (h_weight_bounds τ hτ ω hω).2)⟩
  have h_extra_37 : ∀ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
      ((if (h_witness_58 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) + 2 * (if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
        2 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
          (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω)))) := by
    intro τ hτ
    have hg1 : ∀ ω, 0 ≤ (if (h_witness_58 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    have hg2 : ∀ ω, 0 ≤ (if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) := fun ω => by split_ifs <;> norm_num
    rcases (hL τ hτ).2.2 with hd | hx
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun ω hω => ?_
      obtain ⟨he1, e2_intertwining⟩ := he τ hτ ω hω
      have hpos : 0 ≤ 2 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
          (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) := by positivity
      by_cases h1 : (h_witness_58 ω : ℝ) ≤ #C * T
      · simp only [h1, ↓reduceIte]
        linarith [hg2 ω]
      · push Not at h1
        have l_ne_one : Real.log (#C * T) < Real.log (h_witness_58 ω) := Real.log_lt_log (by positivity) h1
        rw [Real.log_mul c_pos.ne' hT.ne'] at l_ne_one
        have linear_le_tower : Real.log (descent_height_fn τ ω) ≤ Real.log #C := h_log_monotone (det_function_exists τ hτ ω hω).1 (h_forall_lt_length τ hτ hd ω hω)
        have h_exp_eq : δ ≤ (Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
            (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω)) := by linarith
        have h2 : 2 ≤ 2 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
            (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h_delta_nonneg_2]
          linarith
        linarith [hg1 ω, hg2 ω]
    · have hx' : (#(τ.A' ×ˢ B ×ˢ C) : ℝ) ≤
          2 * #{ω ∈ τ.A' ×ˢ B ×ˢ C | τ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 < R₀} := by
        rw [card_product, card_product, ← mul_assoc]
        exact_mod_cast hx
      refine hx'.trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
      have hnn : ∀ ω ∈ τ.A' ×ˢ B ×ˢ C, 0 ≤ 2 * ((if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          1 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
            (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω)))) := fun ω hω => by
        obtain ⟨he1, e2_intertwining⟩ := he τ hτ ω hω
        have := hg2 ω
        positivity
      calc ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 < R₀, 2 * ((1 : ℕ) : ℝ)
          ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C with τ.fiber_count_sigma_approximation_and_partition C ω.1 ω.2.2 < R₀,
              2 * ((if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
                  (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω)))) := by
            refine Finset.sum_le_sum fun ω h_omega_ge_half => ?_
            obtain ⟨hω, hlt⟩ := Finset.mem_filter.mp h_omega_ge_half
            obtain ⟨he1, e2_intertwining⟩ := he τ hτ ω hω
            have hpos : 0 ≤ 1 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
                (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) := by positivity
            by_cases h2 : (h_f_2 ω : ℝ) ≤ #B * T
            · simp only [h2, ↓reduceIte]
              push_cast
              linarith
            · push Not at h2
              have l_ne_one : Real.log (#B * T) < Real.log (h_f_2 ω) := Real.log_lt_log (by positivity) h2
              rw [Real.log_mul b_pos_x.ne' hT.ne'] at l_ne_one
              have hlt' : (h_galois_height τ ω : ℝ) < #B * R₀ := by
                rw [hrx τ hτ ω]
                push_cast
                exact mul_lt_mul_of_pos_left (by exact_mod_cast hlt) b_pos_x
              have linear_le_tower : Real.log (h_galois_height τ ω) < Real.log (#B * R₀) :=
                Real.log_lt_log (by exact_mod_cast (h_weight_bounds τ hτ ω hω).1) hlt'
              rw [Real.log_mul b_pos_x.ne' h_r_pos.ne'] at linear_le_tower
              have h_exp_eq : δ ≤ (Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
                  (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω)) := by
                rw [h_det_eq_7, h_21]
                linarith
              have h3 : 1 ≤ 1 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
                  (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) := by
                rw [div_mul_eq_mul_div, le_div_iff₀ h_delta_nonneg_2]
                linarith
              push_cast
              linarith [hg2 ω]
        _ ≤ ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, 2 * ((if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
                1 / δ * ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
                  (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω hω _ => hnn ω hω
        _ ≤ _ := by
            refine Finset.sum_le_sum fun ω _ => ?_
            rw [mul_add, ← mul_assoc, mul_one_div]
            linarith [hg1 ω]
  have h_t_prop_3 : (#(A ×ˢ B ×ˢ C) : ℝ) ≤ #(A ×ˢ B ×ˢ C) / 10 + 2 * (#(A ×ˢ B ×ˢ C) / 10) +
      2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
        (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) := by
    have h1 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (h_witness_58 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact m_sq_bound
    have h2 : ∑ ω ∈ A ×ˢ B ×ˢ C, (if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) ≤ #(A ×ˢ B ×ˢ C) / 10 := by
      rw [Finset.sum_boole]
      exact h_count_bound
    rw [valuation_bound_estimate_discriminant_solution_decomposition] at h1 h2
    calc (#(A ×ˢ B ×ˢ C) : ℝ) = ∑ τ ∈ L, (#(τ.A' ×ˢ B ×ˢ C) : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, valuation_bound_estimate_discriminant_solution_decomposition]
          simp
      _ ≤ _ := Finset.sum_le_sum h_extra_37
      _ = ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (h_witness_58 ω : ℝ) ≤ #C * T then (1 : ℝ) else 0) +
          2 * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, (if (h_f_2 ω : ℝ) ≤ #B * T then (1 : ℝ) else 0) +
          2 / δ * ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
            (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := by gcongr
  have h_set_eq : ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
        (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) =
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_witness_58 ω) + Real.log (f_witness_2 ω) - Real.log #C - Real.log #B) -
      ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C,
        (Real.log (descent_height_fn τ ω) + Real.log (h_galois_height τ ω) - Real.log #C - Real.log #B) +
      ∑ ω ∈ A ×ˢ B ×ˢ C, (Real.log (h_f_2 ω) - Real.log (f_witness_2 ω)) := by
    rw [valuation_bound_estimate_discriminant_solution_decomposition (fun ω => Real.log (h_witness_58 ω) + Real.log (f_witness_2 ω) - Real.log #C - Real.log #B),
      valuation_bound_estimate_discriminant_solution_decomposition (fun ω => Real.log (h_f_2 ω) - Real.log (f_witness_2 ω)), ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    ring
  rw [hstart, homogeneous_submodule_span] at h_sq_bound_3
  set S := ∑ τ ∈ L, ∑ ω ∈ τ.A' ×ˢ B ×ˢ C, ((Real.log (h_witness_58 ω) - Real.log (descent_height_fn τ ω)) +
    (Real.log (h_f_2 ω) - Real.log (h_galois_height τ ω))) with h_s_def_3
  have h_energy_bound_2 : η / 70 * (galois_descent_data_galois_descent_heights.sup_exponential_weight A n₀ h_setoid).energy_functional P B C ≤ η / 70 * (6 * m) :=
    mul_le_mul_of_nonneg_left h_energy_eq (by positivity)
  have h_card_bound_50 : S / #(A ×ˢ B ×ˢ C) ≤ η * m / 10 + 4 * Real.log 2 / κ := by
    rw [h_set_eq, add_div, sub_div]
    linarith
  have hS : S ≤ #(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ) := by
    rw [div_le_iff₀ card_pos_2] at h_card_bound_50
    linarith
  have h1 : 7 / 10 * #(A ×ˢ B ×ˢ C) ≤ 2 / δ * (#(A ×ˢ B ×ˢ C) * (η * m / 10 + 4 * Real.log 2 / κ)) :=
    (by linarith : 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) ≤ 2 / δ * S).trans
      (mul_le_mul_of_nonneg_left hS (by positivity))
  have h3 : 7 / 10 * δ ≤ 2 * (η * m / 10 + 4 * Real.log 2 / κ) := by
    have h_coeff_eq_9 : (#(A ×ˢ B ×ˢ C) : ℝ) * (7 / 10) ≤
        #(A ×ˢ B ×ˢ C) * (2 * (η * m / 10 + 4 * Real.log 2 / κ) / δ) := by
      calc _ = 7 / 10 * (#(A ×ˢ B ×ˢ C) : ℝ) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    have := le_of_mul_le_mul_left h_coeff_eq_9 card_pos_2
    rwa [le_div_iff₀ h_delta_nonneg_2] at this
  have h5 := mul_le_mul_of_nonneg_right h3 hκ.le
  have reduction_coordinate_height_dichotomy : 2 * (η * m / 10 + 4 * Real.log 2 / κ) * κ = η * m * κ / 5 + 8 * Real.log 2 := by
    field_simp
    ring
  have h7 : 9 / 10 * (η * m) * κ ≤ δ * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have z_sub_x_ne_zero : κ * η * m = η * m * κ := by ring
  have h_log_two_nonneg : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds
