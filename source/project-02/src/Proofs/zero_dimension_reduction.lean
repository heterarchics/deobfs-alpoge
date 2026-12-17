import Proofs.algebraic_integer_height_bound

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data

theorem zero_dimension_reduction_instance : zero_dimension_reduction := by
  intro g r ε B measurable_smul_g F E _ _ _ _ _ hr A S h_separation_3 h_main_bound_4 m hm
  obtain ⟨χ', -, hle⟩ := measurable_smul_g F E hr A Fin.elim0 S h_separation_3 (fun i => Fin.elim0 i)
    (fun w hw => by
      obtain ⟨ι, μ, O, R, hdisc, hO, hR, h_deformation, hsmooth⟩ := h_main_bound_4 w hw
      exact ⟨ι, μ, O, R, hdisc, hO, hR, h_deformation, hsmooth, fun i => Fin.elim0 i⟩)
  intro η θ hη hθ hfin
  refine hle m hm η θ (fun v => ?_) (fun v => ?_) hfin
  · obtain ⟨⟨hneg, h_deformation⟩, h0, top_val_eq⟩ := hη v
    exact ⟨⟨hneg, 0, fun _ _ => by simpa using h_deformation⟩, h0, top_val_eq⟩
  · obtain ⟨⟨hneg, h_deformation⟩, h0, hint⟩ := hθ v
    exact ⟨⟨hneg, 0, fun c _ => by simpa using h_deformation⟩, h0, hint⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.divisor_chart_data
