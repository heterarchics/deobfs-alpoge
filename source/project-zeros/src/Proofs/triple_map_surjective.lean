module

public import Proofs.modular_correction_bounds
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open scoped BigOperators

namespace spectral_character_approximation.modular_action_structure.modular_frame_parameters.approximation_data_structure_inner_product_convergence

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.modular_action_structure.modular_frame_parameters

variable {S : parameter_structure_modular_frame_parameters} {D : Type} [Fintype D] [DecidableEq D] (L : local_data_modular_frame_parameters S D)

theorem full_measurable : uniform_random_variable fun ω => (L.lift_to_power S.r ω, L.V ω, L.A ω) := by
  have hdvd : S.P ^ S.r ∣ S.Ω := ⟨S.w, rfl⟩
  let g : ZMod S.Ω →+* ZMod (S.P ^ S.r) := ZMod.castHom hdvd (ZMod (S.P ^ S.r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let diff_times_count : vec_mod_q D S.Ω →+ vec_mod_q D (S.P ^ S.r) := AddMonoidHom.compLeft g.toAddMonoidHom D
  have h_g_d_bound : Function.Surjective diff_times_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : vec_mod_q D S.Ω × vec_mod_q D S.max_power_def × ((j : Fin S.r) → vec_mod_q D (S.N (j + 1))) × (Fin S.r → vec_mod_q D S.frame_determinant_bounded) →+
      vec_mod_q D (S.P ^ S.r) × vec_mod_q D S.max_power_def × ((j : Fin S.r) → vec_mod_q D (S.N (j + 1))) :=
    diff_times_count.prodMap ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _))
  have hf : Function.Surjective f := by
    rintro ⟨y, v, a⟩
    obtain ⟨x, hx⟩ := h_g_d_bound y
    exact ⟨(x, v, a, 0), by simp [f, hx]⟩
  have h := uniform_random_variable.comp L.unit_interval_measure (surjective_add_hom_is_measurable f hf)
  convert h using 1
  funext ω
  simp [f, diff_times_count, g, local_data_modular_frame_parameters.lift_to_power]
  funext c
  show ((L.select_vector ω c).val : ZMod (S.P ^ S.r)) = ZMod.cast (L.select_vector ω c)
  rw [ZMod.cast_eq_val]

end spectral_character_approximation.modular_action_structure.modular_frame_parameters.approximation_data_structure_inner_product_convergence
