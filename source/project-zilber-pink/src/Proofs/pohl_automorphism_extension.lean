import Mathlib
import Proofs.transcendence_approximation
import Proofs.analytic_closure_operations_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.B

open Filter Topology MvPolynomial
open ideal_geometry_conjectures.Z (matrix_entrywise_analytic_complex_structure_analytic_matrices unit_interval)

noncomputable section

theorem pohl_automorphism_extension {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : transcendence_setup_transcendence_approximation_main k x J T1 I) :
    ∃ z : Fin n → matrix_entrywise_analytic_complex_structure_analytic_matrices, (∀ i s, 0 < ((z i : unit_interval → ℂ) s).im) ∧
      (∀ i, (fun s => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) ∈ matrix_entrywise_analytic_complex_structure_analytic_matrices) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => ideal_geometry_conjectures.upper_half_part ((z i : unit_interval → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : unit_interval, (z i : unit_interval → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      ∀ i, (∃ c, ∀ s, (z i : unit_interval → ℂ) s = c) ↔ i ∈ J := by
  classical
  have : Countable k := hP.finsupp_of_tuple
  have hp : ∀ i, ∃ p : ℂ, 0 < p.im ∧ ideal_geometry_conjectures.upper_half_part p = x i := fun i => by
    obtain ⟨τ, hτ⟩ := abc_analytic_foundation.J.j_hecke_relation_j_invariant_3 (x i)
    exact ⟨τ, τ.im_pos, (dif_pos τ.im_pos).trans hτ⟩
  choose p p1 p2 using hp
  have left_kernel_of_one_minus_eps : ∀ i, i ∉ J → ¬ IsAlgebraic ℚ (x i) := fun i hi h => hi ((hP.mem i).2 (h.tower_top k))
  have hIJ : ∀ i ∈ I, i ∉ J := fun i hi hJi => hP.ind.transcendental ⟨i, hi⟩ ((hP.mem i).1 hJi)
  have nonneg_product_2 : ∀ i, i ∉ J → deriv ideal_geometry_conjectures.upper_half_part (p i) ≠ 0 := fun i hi h =>
    left_kernel_of_one_minus_eps i hi (by simpa [p2] using transcendence_degree_and_diophantine_approximation.prime_property_type.modular_function_critical_value_is_algebraic (p1 i) h)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range fun i : I => x i)) (x i) := fun i => by
    have := hP.alg i
    rwa [Set.image_eq_range] at this
  obtain ⟨μ, hμ⟩ : ∃ μ : I → ℂ, LinearIndependent (IntermediateField.adjoin k (Set.range x)) μ := by
    have h2 : Countable (IntermediateField.adjoin k (Set.range x)) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le _ _).trans (by simp))
    obtain ⟨t, ht⟩ := ideal_geometry_conjectures.Z.complex_endomorphism_extension.countable_field_transcendence_bound_result ((IntermediateField.adjoin k (Set.range x)).restrictScalars ℚ) h2
      (Fintype.card I)
    exact ⟨_, (ht.comp _ (Fintype.equivFin I).injective).linearIndependent⟩
  have h_linear_map : ∀ a b : ℂ, AnalyticAt ℂ (fun u => a + b * u) 0 := fun a b => by fun_prop
  obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := transcendence_approximation_main.A.local_ring_existence (K := k) x I hP.ind halg
    (fun i u => ideal_geometry_conjectures.upper_half_part (p i + μ i / deriv ideal_geometry_conjectures.upper_half_part (p i) * u)) fun i =>
      ⟨(transcendence_degree_and_diophantine_approximation.prime_property_type.modular_function_analytic_on_upper_half_plane (p1 i)).comp_of_eq (h_linear_map _ _) (by simp), by simp [p2]⟩
  have preserves_independence : ∀ a : I, HasDerivAt (g a) (μ a) 0 := fun a => by
    refine (((transcendence_degree_and_diophantine_approximation.prime_property_type.modular_function_analytic_on_upper_half_plane (p1 a)).differentiableAt.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).const_mul
        _).const_add _) (by simp)).congr_deriv ?_).congr_of_eventuallyEq (g2 a)
    rw [mul_one, mul_div_cancel₀ _ (nonneg_product_2 a (hIJ a a.2))]
  have pow_le_house_pow : ∀ f, f ∉ J → ∀ c, ¬ ∀ᶠ u in 𝓝 (0 : ℂ), g f u = c := by
    intro f hf c hc
    set ρ : Option I → Fin n := fun o => o.elim f fun a => a with hρ
    have h1 := transcendence_approximation_main.A.root_map_closed_map (K := k) (fun o : Option I => o.elim (x f) fun a : I => x a)
      (fun _ : Unit => (none : Option I)) (fun _ _ _ => rfl)
      (algebraicIndependent_unique_type_iff.2 ((hP.mem f).not.1 hf)) fun F hF o ho => by
        rcases o with _ | a
        · exact absurd ⟨(), rfl⟩ ho
        have e0 : x ∘ ρ = fun o : Option I => o.elim (x f) fun a : I => x a := by
          funext o; cases o <;> rfl
        have hF' : aeval x (rename ρ F) = 0 := by
          rw [aeval_rename, e0]; exact hF
        have h2 := transcendence_approximation_main.A.vanishing_derivative_sum (K := k) (H := fun o => g (ρ o)) (H' := fun o : Option I => o.elim 0 μ) (s := 0)
          (by
            rintro (_ | b)
            · exact (hasDerivAt_const 0 c).congr_of_eventuallyEq hc
            · exact preserves_independence b) (F := F) ((eta2_over_eta3_cubed _ hF').mono fun u hu => by rwa [aeval_rename] at hu)
        set L := IntermediateField.adjoin k (Set.range x)
        let matrix_to_pair_linear_map : Option I → L := fun o => ⟨x (ρ o), IntermediateField.subset_adjoin _ _ ⟨ρ o, rfl⟩⟩
        have h3 : ∀ G : MvPolynomial (Option I) k, aeval (fun o => g (ρ o) 0) G = ((aeval matrix_to_pair_linear_map G : L) : ℂ) := fun G => by
          rw [show (fun o => g (ρ o) 0) = fun o => ((matrix_to_pair_linear_map o : L) : ℂ) from funext fun o => (g1 _).2]
          exact (comp_aeval_apply matrix_to_pair_linear_map (IntermediateField.val L) G).symm
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add] at h2
        have h4 := Fintype.linearIndependent_iff.1 hμ _ ((Finset.sum_congr rfl fun b _ =>
          congrArg (· * μ b) (h3 (pderiv (some b) F))).symm.trans h2) a
        have h5 := h3 (pderiv (some a) F)
        rw [h4] at h5
        have e2 : (fun o : Option I => o.elim (x f) fun a : I => x a) = fun o => g (ρ o) 0 := by
          funext o; cases o <;> simp [ρ, (g1 _).2]
        rw [e2, h5]
        rfl
    exact (hP.ind.option_iff_transcendental (x f)).1 h1
      (IntermediateField.isAlgebraic_adjoin_iff.1 (halg f))
  have h_extra_7 : ∀ i, i ∈ J → ∀ᶠ u in 𝓝 (0 : ℂ), g i u = x i := by
    intro i hi
    obtain ⟨m, hm0, hm⟩ := (hP.mem i).1 hi
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), Polynomial.aeval (g i u) m = 0 := by
      have h0 : aeval x (Polynomial.aeval (X i : MvPolynomial (Fin n) k) m) = 0 := by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]; exact hm
      filter_upwards [eta2_over_eta3_cubed _ h0] with u hu
      rwa [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X] at hu
    rcases (g1 i).1.eventually_constant_or_nhds_le_map_nhds with h | h
    · simpa only [(g1 i).2] using h
    · exfalso
      have h2 : {w : ℂ | (m.map (algebraMap k ℂ)).IsRoot w} ∈ 𝓝 (g i 0) := h (Filter.mem_map.2 (h1.mono fun u hu => by
        simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hu))
      exact hm0 ((Polynomial.map_eq_zero_iff (algebraMap k ℂ).injective).1
        (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds _ h2)))
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ i, ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p i ∧ (∀ᶠ u in 𝓝 0, ideal_geometry_conjectures.upper_half_part (Z u) = g i u) ∧
      (i ∈ I → ∃ b, ∀ u, Z u = p i + b * u) ∧ (i ∈ J → ∀ u, Z u = p i) := fun i => by
    by_cases h1 : i ∈ I
    · exact ⟨_, h_linear_map _ _, by simp, (g2 ⟨i, h1⟩).symm, fun _ => ⟨_, fun _ => rfl⟩, fun h => absurd h (hIJ i h1)⟩
    by_cases h2 : i ∈ J
    · exact ⟨fun _ => p i, analyticAt_const, rfl, (h_extra_7 i h2).mono fun u hu => by rw [hu, p2],
        fun h => absurd h h1, fun _ _ => rfl⟩
    · obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := transcendence_degree_and_diophantine_approximation.prime_property_type.lift ideal_geometry_conjectures.upper_half_part (g i) (p i) (transcendence_degree_and_diophantine_approximation.prime_property_type.modular_function_analytic_on_upper_half_plane (p1 i)) (nonneg_product_2 i h2) (g1 i).1
        ((g1 i).2.trans (p2 i).symm)
      exact ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure, fun h => absurd h h1, fun h => absurd h h2⟩
  choose Z integer_matrix_one total_scale power_p_minus_one_in_closure four_vector_interleave convexity_bound using one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (power_p_minus_one_in_closure i).and
    ((integer_matrix_one i).eventually_analyticAt.and (g1 i).1.eventually_analyticAt)).and (eventually_all.2 fun i =>
      (integer_matrix_one i).continuousAt.tendsto.eventually (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (show 0 < (Z i 0).im from total_scale i ▸ p1 i))))
  have local_coefficient : ∀ i, AnalyticOnNhd ℂ (Z i) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have component_x : ∀ i, AnalyticOnNhd ℂ (g i) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.2
  refine ⟨fun i => transcendence_degree_and_diophantine_approximation.prime_property_type.perturbed_matrix hδ _ (local_coefficient i), fun i s => (hb _ (transcendence_degree_and_diophantine_approximation.prime_property_type.scaled_real_in_ball hδ s.2)).2 i, fun i => ?_,
    fun G => ?_, fun i hi => ?_, fun i => ?_⟩
  · convert (transcendence_degree_and_diophantine_approximation.prime_property_type.perturbed_matrix hδ _ (component_x i)).2 using 1
    funext s
    exact ((hb _ (transcendence_degree_and_diophantine_approximation.prime_property_type.scaled_real_in_ball hδ s.2)).1 i).1
  · have e1 : ∀ s : unit_interval, (fun i => ideal_geometry_conjectures.upper_half_part ((transcendence_degree_and_diophantine_approximation.prime_property_type.perturbed_matrix hδ _ (local_coefficient i) : unit_interval → ℂ) s)) =
        fun i => g i ((δ * s : ℝ) : ℂ) := fun s => funext fun i => ((hb _ (transcendence_degree_and_diophantine_approximation.prime_property_type.scaled_real_in_ball hδ s.2)).1 i).1
    refine Iff.trans (forall_congr' fun s => Eq.congr_left (congrArg (aeval · G) (e1 s)))
      ((transcendence_degree_and_diophantine_approximation.prime_property_type.constant_on_segment_iff_eventually_constant hδ (fun u => aeval (fun i => g i u) G)
        (fun u hu => ideal_geometry_conjectures.Z.polynomial_specialization.mv_poly_aeval_analytic _ u (fun i => component_x i u hu) G) 0).trans ⟨fun h => ?_, eta2_over_eta3_cubed G⟩)
    simpa only [(g1 _).2] using h.self_of_nhds
  · obtain ⟨b, h⟩ := four_vector_interleave i hi
    exact ⟨p i, b * δ, fun s => (h _).trans (by push_cast; ring)⟩
  · refine ⟨fun ⟨c, h⟩ => by_contra fun hi => pow_le_house_pow i hi (ideal_geometry_conjectures.upper_half_part c) ?_, fun h => ⟨p i, fun s => convexity_bound i h _⟩⟩
    filter_upwards [(transcendence_degree_and_diophantine_approximation.prime_property_type.constant_on_segment_iff_eventually_constant hδ _ (local_coefficient i) c).1 h, power_p_minus_one_in_closure i] with u h1 h2
    rw [← h2, h1]

end

end transcendence_approximation_main.B
