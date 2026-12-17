import Proofs.schneider_transcendence_height
import Proofs.valuation_composition
import Proofs.valuation_compat
import Proofs.transcendence_basis_fg

noncomputable section

open MvPolynomial bounded_height_framework.V bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height

namespace bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

theorem p_th_power_series_coeff_nonzero {k K : Type} [Field k] [Field K] [Algebra k K] {Y : presentation_data_descent_data_frobenius_lifting k K} {Δ : delta_structure Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.delta_solution_property m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [curried_module, h0])

theorem nonneg_log_discriminant (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end bounded_height_framework.schneider_transcendence_height.transcendence_basis_valuation_composition

namespace bounded_height_framework.schneider_transcendence_height

open transcendence_basis_valuation_composition valuation_ring_hom_properties

theorem implication_chain_five_proved : implication_chain_5_schneider_transcendence_height := by
  intro index_to_variable h_alg_bound alg rel height_bound_from_finite_field k K _ _ _ _ Y Δ p m e τ f q c hk last_component_3 hc hq
  classical
  have rational_in_zmultiples_implies_zero : f 0 ≠ 0 := p_th_power_series_coeff_nonzero last_component_3
  obtain ⟨r, t, ht⟩ := exists_transcendence_basis_of_fg hk
  obtain ⟨fast_growing_structure, quaternion_complex_linear_matrix, h_min_spec, hrel⟩ := rel k K Y Δ p m r τ f t hk ht last_component_3
  let h_kronecker_mem : Finset K := fast_growing_structure ∪ fast_growing_structure.image (·⁻¹) ∪ quaternion_complex_linear_matrix ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨wronskian_valuation_bounds, g1, wronskian_valuation_bounds_2, h_eigenvector_3, existence_special_eigenvector⟩ := h_alg_bound k K Y h_kronecker_mem
  refine ⟨wronskian_valuation_bounds * q 0, g1 + e, wronskian_valuation_bounds_2.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero h_eigenvector_3 (mul_ne_zero hc rational_in_zmultiples_implies_zero)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have affine_theta_formula := transitivity_finite_generation hk hF
  obtain ⟨r', t', ht'⟩ := exists_transcendence_basis_of_fg affine_theta_formula
  obtain ⟨h, kernel_zero_submodule, height_bound_with_discriminant_height_and_lattice_definitions, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => coord_ratios_algebraic ht' a)
  choose analytic_stratification_jets cramer_rule_det using hrel
  let B : ℕ → ℝ := fun d => max kernel_zero_submodule 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (analytic_stratification_jets d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ quaternion_complex_linear_matrix} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := height_bound_from_finite_field F ι r' t' C affine_theta_formula ht'
  have h_quat_linear : ∀ i : Fin p, f i.succ / f 0 ∈ quaternion_complex_linear_matrix := fun i => h_min_spec i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, h_quat_linear i⟩))).subset ?_
  rintro v ⟨y, hyp, h_g_exists_2, h_weight_3, fatou_component⟩
  rw [map_mul] at h_g_exists_2
  have aeval_wronskian_ne_zero : aeval y wronskian_valuation_bounds ≠ 0 := left_ne_zero_of_mul h_g_exists_2
  have aeval_q_zero_ne_zero : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul h_g_exists_2
  obtain ⟨s, h_mul_le_12, hsk, hsx⟩ := existence_special_eigenvector F y hyp aeval_wronskian_ne_zero
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have h_extra_59 : ∀ a ∈ fast_growing_structure, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨h_mul_le_12 a (by simp [h_kronecker_mem, ha]), h_mul_le_12 _ (by
      simp only [h_kronecker_mem, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have matrix_mem_a : ∀ a ∈ quaternion_complex_linear_matrix, a ∈ s.A := fun a ha => h_mul_le_12 a (by simp [h_kronecker_mem, ha])
  have inv_in_set : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => h_mul_le_12 _ (by simp [h_kronecker_mem])
  have hq_mem : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (comp_valuation_aeval_homogeneous s hsk Y.x y hsx (hq j).1).2
  have h_prod_mem : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (comp_valuation_aeval_homogeneous s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ hypothesis_pi h_idx i
    have hL := nonneg_log_discriminant E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_idx (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ kernel_zero_submodule * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : kernel_zero_submodule * (d + H) ≤ max kernel_zero_submodule 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right kernel_zero_submodule 0)
      calc X ≤ max kernel_zero_submodule 0 * (d + H) := hX.trans h1
        _ ≤ max kernel_zero_submodule 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha h_log_height_bound =>
      hB _ (hA E π hypothesis_pi hinv a (Set.mem_insert_of_mem _ ha) h_log_height_bound)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_c_in_pi_a : ∀ c ∈ T, c ∈ π.A := fun c hc => h_idx (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := cramer_rule_det d E (comp π s) (T.image π.val) rfl
        (fun a ha => comp_valuation_unit_or_zero hπ (h_extra_59 a ha).1 (h_extra_59 a ha).2)
        (fun a ha => comp_domain_mem_iff.2 ⟨matrix_mem_a a ha, h_idx (Sum.inl ⟨a, ha⟩)⟩) (comp_valuation_rational_mem hπ hsk)
        (fun w hw => composition_preserves_valuation_subring_property index_to_variable Δ s hπ y T hsk hsx hy0 inv_in_set h_c_in_pi_a h_weight_3 w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [comp_val_apply, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_idx (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_c_in_pi_a c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ analytic_stratification_jets d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (analytic_stratification_jets d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (analytic_stratification_jets d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (analytic_stratification_jets d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_idx (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_idx (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π hypothesis_pi hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := fatou_component i
    rw [hq_mem, hq_mem] at h1
    have hmem : f i.succ / f 0 ∈ s.A := matrix_mem_a _ (h_quat_linear i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, valuation_val_mul s (h_prod_mem 0) hmem] at h1
    have kernel_nonzero : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← hq_mem]
      exact aeval_q_zero_ne_zero
    exact mul_right_cancel₀ kernel_nonzero (by rw [h1]; ring)

end bounded_height_framework.schneider_transcendence_height
