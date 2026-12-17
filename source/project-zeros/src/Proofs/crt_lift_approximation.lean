module

public import Proofs.diophantine_approximation_stability
public import Proofs.equivariant_lattice_pairing
public import Proofs.crt_independence_lift
public import Proofs.uniform_random_var_equiv
public import Proofs.independent_family_props
public import Proofs.field_encoding_injectivity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.crt_lift_independence_preservation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem is_zmod_reduction (E : main_structure_spectral_character_approximation L) (r : ℕ) {q : ℕ} (X : product_finite_type → vec_mod_q E.w.D q) (o : product_finite_type) (j : E.w.D) :
    E.lift_to_power r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [main_structure_spectral_character_approximation.lift_to_power, basis_repr_to_zmod, field_galois_approximation.main_construction_data_additive_combinatorics_sieve.twisted_module_map, basis_repr_rounding]

theorem preservation_under (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : product_finite_type → vec_mod_q E.w.D E.top) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (shifted_pair Y H)) :
    uniform_random_variable (shifted_pair (E.lift_to_power r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let diff_times_count : vec_mod_q E.w.D E.top →+ vec_mod_q E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_g_d_bound : Function.Surjective diff_times_count := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : vec_mod_q E.w.D E.top × vec_mod_q E.w.D (E.complement_power r) →+ vec_mod_q E.w.D (E.P ^ r) × vec_mod_q E.w.D (E.complement_power r) :=
    diff_times_count.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_g_d_bound y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := uniform_random_variable.comp h (surjective_add_hom_is_measurable f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.lift_to_power r Y o j = ZMod.cast (Y o j)
  rw [is_zmod_reduction, ZMod.cast_eq_val, Int.cast_natCast]

theorem satisfies_crt_lift_independence_preservation (E : main_structure_spectral_character_approximation L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : product_finite_type → vec_mod_q E.w.D E.top) (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) (h : uniform_random_variable (shifted_pair Y H)) :
    uniform_random_variable (E.lift_top_mod_p_pow_r r Y H) := by
  have hp := preservation_under E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.complement_power r = N →
      uniform_random_variable (fun o (j : E.w.D) => ((((E.lift_to_power r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (sieve_data_structure_spectral_character_approximation.lift_top_mod_p_pow_r (E.lift_to_power r Y) H hp).1
  exact key E.top (by simp only [main_structure_spectral_character_approximation.complement_power, main_structure_spectral_character_approximation.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem degree_bound_from_crt_lift_independence_preservation (E : main_structure_spectral_character_approximation L) {m r : ℕ} (hs : E.good_norm_condition m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.lower_bound_on_M
  have lo_sq_bound : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ lo_sq_bound) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem commutes_with_shift (E : main_structure_spectral_character_approximation L) (r : ℕ) (g : equiv_relabeling_as_monodromy_matrix) (X : product_finite_type → vec_mod_q E.w.D E.top)
    (H : product_finite_type → vec_mod_q E.w.D (E.complement_power r)) : E.lift_top_mod_p_pow_r r (loc_action g X) (loc_action g H) = loc_action g (E.lift_top_mod_p_pow_r r X H) := by
  funext o j
  simp only [main_structure_spectral_character_approximation.lift_top_mod_p_pow_r, is_zmod_reduction, loc_action, Function.comp]

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework.crt_lift_independence_preservation

namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_approximation_existence_crt_combining_and_approximation_framework : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (δ : ℝ) (a : bounded_measurable_function L), E.parameter_size_constraints_complexity_degree_bounds m a E.top →
      ∀ (X₀ : product_finite_type → vec_mod_q E.w.D E.top) (H₀ : product_finite_type → vec_mod_q E.w.D (E.complement_power r)), uniform_random_variable (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.eval_S a E.top X₀) (E.eval_S a E.top (E.lift_top_mod_p_pow_r r X₀ H₀)) ≤ δ → E.approximation_property_diophantine_approximation_main_10 m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a h_good_regime X₀ H₀ hU₀ hd hs X H hU
  have hr := crt_lift_independence_preservation.degree_bound_from_crt_lift_independence_preservation E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := uniform_random_variable.conj_pair_local (E₀ := X₀) (w_target := H₀) (E := X) (E' := H) hU₀ hU
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m a := ⟨h_good_regime.1, h_good_regime.2.1, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, h_good_regime.2.2.2.1⟩
  have heqv := E.ℛ.eqv hypotheses_imply_all_satisfying h_good_regime.2.2.2.2
  have h_x_nonneg : uniform_random_variable X₀ := uniform_random_variable.fst_2 hU₀
  have hR₀ : uniform_random_variable (E.lift_top_mod_p_pow_r r X₀ H₀) := crt_lift_independence_preservation.satisfies_crt_lift_independence_preservation E r hr X₀ H₀ hU₀
  rw [crt_lift_independence_preservation.commutes_with_shift]
  simp only [main_structure_spectral_character_approximation.eval_S] at hd ⊢
  rw [← heqv g X₀ h_x_nonneg, ← heqv g _ hR₀, E.S.projection_commutes_with_group_action, E.S.projection_commutes_with_group_action, _root_.dist_smul]
  exact hd

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end
