module
public import Proofs.product_entropy_bounds
public import Proofs.valuation_algebraic_laws
public import Proofs.valuation_basis_partition
public import Proofs.epsilon_bound_inequality
public import Proofs.conditional_independence
public import Proofs.entropy_pushforward_measure
public import Proofs.product_measure_slices

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_quotient_product_measure
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K)))

theorem valuation_update_equiv_valuation_quotient_product_measure (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P)
    (a a' : K) :
    reduce_element P (Function.update n q (n q + 1)) a = reduce_element P (Function.update n q (n q + 1)) a' ↔
      reduce_element P n a = reduce_element P n a' ∧ a - a' ∈ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1) := by
  have hle : n ≤ Function.update n q (n q + 1) := by
    intro q'
    by_cases h : q' = q
    · subst h
      simp
    · simp [Function.update_of_ne h]
  constructor
  · intro h
    refine ⟨valuation_basis_relations.valuation_order_comparison_valuation_basis_relations P hle h, ?_⟩
    have h' := congrFun h q
    rw [valuation_algebraic_properties_2.neighborhood_eq_iff q _ a a' hq] at h'
    simpa using h'
  · rintro ⟨h, hx⟩
    funext q'
    by_cases hq' : q' ∈ P
    · rw [valuation_algebraic_properties_2.neighborhood_eq_iff q' _ a a' hq']
      by_cases h_eq_q : q' = q
      · subst h_eq_q
        simpa using hx
      · have h' := congrFun h q'
        rw [valuation_algebraic_properties_2.neighborhood_eq_iff q' _ a a' hq'] at h'
        simpa [Function.update_of_ne h_eq_q] using h'
    · simp [reduce_element, hq']

theorem valuation_subtraction_invariant (n : HeightOneSpectrum (𝓞 K) → ℤ) (s : K) {a a' : K} (h : reduce_element P n a = reduce_element P n a') :
    reduce_element P n (s - a) = reduce_element P n (s - a') := by
  funext q
  by_cases hq : q ∈ P
  · rw [valuation_algebraic_properties_2.neighborhood_eq_iff q _ _ _ hq]
    have h' := congrFun h q
    rw [valuation_algebraic_properties_2.neighborhood_eq_iff q _ a a' hq] at h'
    have := (valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q)).neg_mem h'
    simpa [sub_sub_sub_cancel_left] using this
  · simp [reduce_element, hq]

abbrev quotient_residue_class (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a : K) :
    K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1) :=
  QuotientAddGroup.mk a

theorem quotient_eq_iff_mem_ideal (n : HeightOneSpectrum (𝓞 K) → ℤ) (q : HeightOneSpectrum (𝓞 K)) (a a' : K) :
    quotient_residue_class n q a = quotient_residue_class n q a' ↔ a - a' ∈ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1) := by
  rw [quotient_residue_class, quotient_residue_class, QuotientAddGroup.eq]
  constructor
  · intro h
    have := (valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this
  · intro h
    have := (valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1)).neg_mem h
    simpa [neg_add_eq_sub] using this

theorem integral_difference_decomposition {Ω β : Type} (hL : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals)
    (n : HeightOneSpectrum (𝓞 K) → ℤ) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) (a : Ω → K) (Y₀ : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals a (fun ω => (Y₀ ω, reduce_element P n (a ω))) -
        μ.conditional_entropy_entropy_mutual_information_fundamentals a (fun ω => (Y₀ ω, reduce_element P (Function.update n q (n q + 1)) (a ω))) =
      μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => quotient_residue_class n q (a ω)) (fun ω => (Y₀ ω, reduce_element P n (a ω))) := by
  set x : Ω → K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1) := fun ω => quotient_residue_class n q (a ω) with hx
  set Y : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (Y₀ ω, reduce_element P n (a ω)) with hY
  set Y' : Ω → β × (HeightOneSpectrum (𝓞 K) → Set K) :=
    fun ω => (Y₀ ω, reduce_element P (Function.update n q (n q + 1)) (a ω)) with hY'
  have h1 : μ.conditional_entropy_entropy_mutual_information_fundamentals a Y = μ.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => (a ω, x ω)) Y := by
    refine conditional_independence_equality_2.conditional_independence_swap_conditional_independence_equality hL hμ a (fun ω => (a ω, x ω)) Y ?_ ?_
    · intro ω _ ω' _ h
      have ha : a ω = a ω' := (Prod.ext_iff.1 h).2
      simp only [hx, ha]
    · intro ω _ ω' _ h
      exact (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h2 := (hL μ a Y x hμ).2.2.2.2.2
  have h3 : μ.conditional_entropy_entropy_mutual_information_fundamentals a (fun ω => (Y ω, x ω)) = μ.conditional_entropy_entropy_mutual_information_fundamentals a Y' := by
    refine conditional_independence_equality_2.conditional_independence_equality hL hμ a _ Y' ?_ ?_
    · intro ω _ ω' _ h
      simp only [Prod.mk.injEq, hY, hx] at h
      simp only [hY', Prod.mk.injEq]
      exact ⟨h.1.1, (valuation_update_equiv_valuation_quotient_product_measure P n hq _ _).2 ⟨h.1.2, (quotient_eq_iff_mem_ideal n q _ _).1 h.2⟩⟩
    · intro ω _ ω' _ h
      simp only [hY', Prod.mk.injEq] at h
      have hr := (valuation_update_equiv_valuation_quotient_product_measure P n hq _ _).1 h.2
      simp only [hY, hx, Prod.mk.injEq]
      exact ⟨⟨h.1, hr.1⟩, (quotient_eq_iff_mem_ideal n q _ _).2 hr.2⟩
  linarith

theorem finite_measure_probability {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (finitely_supported_weighted_measure.uniformly_bounded_finite_collection s).is_probability_measure_entropy_mutual_information_fundamentals := by
  refine ⟨fun _ => by simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [finitely_supported_weighted_measure.uniformly_bounded_finite_collection, this]

theorem product_measure_first_projection {Ω₁ Ω₂ : Type} (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω₁ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => E ω.1) = μ₁.measure_of_event E := by
  rw [product_measure_slices.product_measure_marginal_product_measure_slices]
  dsimp only
  rw [← sum_mul, h₂.2, one_mul]

theorem product_measure_fiber_measure {Ω₁ Ω₂ : Type} (μ₁ : finitely_supported_weighted_measure Ω₁) (μ₂ : finitely_supported_weighted_measure Ω₂) (h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals) (E : Ω₂ → Prop) :
    (μ₁.finset_prod_x μ₂).measure_of_event (fun ω => E ω.2) = μ₂.measure_of_event E := by
  rw [product_measure_slices.product_measure_marginal_product_measure_slices]
  unfold finitely_supported_weighted_measure.measure_of_event
  rw [sum_filter]
  refine sum_congr rfl fun ω₂ _ => ?_
  by_cases h : E ω₂
  · simp only [h, filter_true_of_mem fun _ _ => trivial, ite_true]
    rw [h₁.2, mul_one]
  · simp [h]

theorem joint_distribution_pair_trivial {Ω α β : Type} (hL : entropy_axioms) {μ : finitely_supported_weighted_measure Ω} (hμ : μ.is_probability_measure_entropy_mutual_information_fundamentals) (X : Ω → α) (Y : Ω → β) :
    μ.conditional_entropy_entropy_mutual_information_fundamentals X Y = μ.conditional_entropy_entropy_mutual_information_fundamentals X (fun ω => ((), Y ω)) :=
  conditional_independence_equality_2.conditional_independence_equality hL hμ X Y _ (fun _ _ _ _ h => by rw [h])
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).2)

theorem height_spectrum_separation_bound (hL : entropy_axioms) {ε κ κ' : ℝ} (hA : product_entropy_bound_with_collision ε κ) (A B C : Finset K) (σ : galois_descent_data_galois_descent_heights K)
    (R₀ : ℕ) (hσ : σ.bad_partition_condition P A B C ε κ' R₀) (hB : B.Nonempty) (hC : C.Nonempty) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) :
    κ < (((finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A').finset_prod_x (finitely_supported_weighted_measure.uniformly_bounded_finite_collection B)).indicator_embed fun ω => (ω.1 + ω.2, reduce_element P σ.n ω.1)).measure_of_event
      fun p => p.1.1 - p.2.1 ∉ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1) := by
  set n := σ.n
  set n' := Function.update n q (n q + 1)
  set μ₁ := finitely_supported_weighted_measure.uniformly_bounded_finite_collection σ.A'
  set μ₂ := finitely_supported_weighted_measure.uniformly_bounded_finite_collection B
  set L := finitely_supported_weighted_measure.uniformly_bounded_finite_collection (σ.A' ×ˢ B ×ˢ C)
  have h₁ : μ₁.is_probability_measure_entropy_mutual_information_fundamentals := finite_measure_probability hσ.1.2.1
  have h₂ : μ₂.is_probability_measure_entropy_mutual_information_fundamentals := finite_measure_probability hB
  have h_t_2 : (μ₁.finset_prod_x μ₂).is_probability_measure_entropy_mutual_information_fundamentals := by
    refine ⟨fun ω => mul_nonneg (h₁.1 _) (h₂.1 _), ?_⟩
    have := product_measure_first_projection μ₁ μ₂ h₂ (fun _ => True)
    simp only [finitely_supported_weighted_measure.measure_of_event, filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this, h₁.2]
  have l3_def : L.is_probability_measure_entropy_mutual_information_fundamentals := finite_measure_probability (hσ.1.2.1.product (hB.product hC))
  set W : K × K → K × (HeightOneSpectrum (𝓞 K) → Set K) := fun ω => (ω.1 + ω.2, reduce_element P n ω.1) with hW
  set x : K → K ⧸ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (n q + 1) := quotient_residue_class n q with hx
  have hlt := epsilon_increment_inequality.strict_inequality_after_n_increment P A B C σ ε κ' R₀ hσ hq
  have h_sq_bound_3 : σ.ev_join_meet_defect P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : galois_descent_data_galois_descent_heights K).ev_join_meet_defect P B C =
      (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => x ω.1) W := by
    have e₁ : L.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P n ω.1)) =
        (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2, reduce_element P n ω.1)) :=
      entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _ fun E =>
        entropy_and_uniform_measure.triple_uniform_marginalizes_to_pair σ.A' B C hC fun index_map_fin2_to_fin7 => E (index_map_fin2_to_fin7.1, (index_map_fin2_to_fin7.1 + index_map_fin2_to_fin7.2, reduce_element P n index_map_fin2_to_fin7.1))
    have e₂ : L.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2.1, reduce_element P n' ω.1)) =
        (μ₁.finset_prod_x μ₂).conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => (ω.1 + ω.2, reduce_element P n' ω.1)) :=
      entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _ fun E =>
        entropy_and_uniform_measure.triple_uniform_marginalizes_to_pair σ.A' B C hC fun index_map_fin2_to_fin7 => E (index_map_fin2_to_fin7.1, (index_map_fin2_to_fin7.1 + index_map_fin2_to_fin7.2, reduce_element P n' index_map_fin2_to_fin7.1))
    have e₃ := integral_difference_decomposition P hL h_t_2 n hq (fun ω => ω.1) (fun ω => ω.1 + ω.2)
    simp only [galois_descent_data_galois_descent_heights.ev_join_meet_defect, galois_descent_data_galois_descent_heights.C_measure_equals]
    linarith
  have h_energy_eq : σ.energy_functional P B C - (⟨σ.A', n', σ.lam, σ.mu, σ.F⟩ : galois_descent_data_galois_descent_heights K).energy_functional P B C =
      μ₁.conditional_entropy_entropy_mutual_information_fundamentals x (reduce_element P n) + μ₂.conditional_entropy_entropy_mutual_information_fundamentals x (reduce_element P n) := by
    have ta : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.1) (fun ω => reduce_element P m ω.1) = μ₁.conditional_entropy_entropy_mutual_information_fundamentals (fun a => a) (reduce_element P m) :=
      fun m => entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _ fun E => by
        rw [entropy_and_uniform_measure.triple_uniform_marginalizes_to_pair σ.A' B C hC fun index_map_fin2_to_fin7 => E (index_map_fin2_to_fin7.1, reduce_element P m index_map_fin2_to_fin7.1)]
        exact product_measure_first_projection μ₁ μ₂ h₂ fun a => E (a, reduce_element P m a)
    have tb : ∀ m : HeightOneSpectrum (𝓞 K) → ℤ,
        L.conditional_entropy_entropy_mutual_information_fundamentals (fun ω => ω.2.1) (fun ω => reduce_element P m ω.2.1) = μ₂.conditional_entropy_entropy_mutual_information_fundamentals (fun b => b) (reduce_element P m) :=
      fun m => entropy_and_uniform_measure.joint_entropy_congruence_of_pushforward _ _ _ _ _ _ fun E => by
        rw [entropy_and_uniform_measure.triple_uniform_marginalizes_to_pair σ.A' B C hC fun index_map_fin2_to_fin7 => E (index_map_fin2_to_fin7.2, reduce_element P m index_map_fin2_to_fin7.2)]
        exact product_measure_fiber_measure μ₁ μ₂ h₁ fun b => E (b, reduce_element P m b)
    have idempotent_commutes_with_a := integral_difference_decomposition P hL h₁ n hq (fun a => a) (fun _ => ())
    have matrix_dim := integral_difference_decomposition P hL h₂ n hq (fun b => b) (fun _ => ())
    rw [← joint_distribution_pair_trivial hL h₁, ← joint_distribution_pair_trivial hL h₁, ← joint_distribution_pair_trivial hL h₁] at idempotent_commutes_with_a
    rw [← joint_distribution_pair_trivial hL h₂, ← joint_distribution_pair_trivial hL h₂, ← joint_distribution_pair_trivial hL h₂] at matrix_dim
    simp only [galois_descent_data_galois_descent_heights.energy_functional, galois_descent_data_galois_descent_heights.C_measure_equals]
    rw [ta n, ta n', tb n, tb n']
    linarith
  have det_bound_divisibility : (μ₁.finset_prod_x μ₂).y_determines_x W (fun ω => (reduce_element P n ω.1, reduce_element P n ω.2, x ω.1 + x ω.2)) := by
    intro ω _ ω' _ h
    simp only [hW, Prod.mk.injEq] at h
    have hb : ω.2 = ω.1 + ω.2 - ω.1 := by ring
    have hb' : ω'.2 = ω'.1 + ω'.2 - ω'.1 := by ring
    have hr : reduce_element P n ω.2 = reduce_element P n ω'.2 := by
      rw [hb, hb', h.1]
      exact valuation_subtraction_invariant P n _ h.2
    have hs : x ω.1 + x ω.2 = x ω'.1 + x ω'.2 := by
      simp only [hx, quotient_residue_class, ← QuotientAddGroup.mk_add, h.1]
    simp only [Prod.mk.injEq]
    exact ⟨h.2, hr, hs⟩
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun p : (K × K) × (K × K) => x p.1.1 ≠ x p.2.1) =
      fun p => p.1.1 - p.2.1 ∉ valuation_algebraic_properties_2.valuation_add_subgroup_valuation_algebraic_properties_2 q (σ.n q + 1) :=
    funext fun p => propext (by rw [ne_eq, hx, quotient_eq_iff_mem_ideal])
  by_contra hle
  push Not at hle
  rw [← homogeneous_form_eval_diophantine_approximation_main_2] at hle
  have h_witness_54 := hA μ₁ μ₂ x (reduce_element P n) x (reduce_element P n) W h₁ h₂ det_bound_divisibility hle
  rw [← h_sq_bound_3, ← h_energy_eq] at h_witness_54
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.valuation_quotient_product_measure
