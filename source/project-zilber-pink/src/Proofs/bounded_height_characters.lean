import Proofs.polynomial_separation
import Proofs.character_span_nonvanishing
import Proofs.special_set_lift
import Proofs.automorphic_transfer_chain_2
import Proofs.subalgebra_analytic_closure
import Proofs.automorphic_form_structure_2
import Proofs.bounded_complex_properties

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace diophantine_approximation_bounds_7.character_span_and_polynomial_separation
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.augmented_filter_structure automorphic_transfer_framework.analytic_coordinate_subalgebra Set Filter MvPolynomial
open approximation_growth_bounds (complex_structure_matrix)
theorem finite_set_of_characters (n δ : ℕ) : {χ : vec_2 n ℚ | rational_bounded_by δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem simple_monotone_existence_main (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (y : full_theorem_hypotheses) (d : submodule_correspondence_property) (t : local_contractibility) (lc : compact_intersection_finiteness) (good_dim : weight_inclusion) (property_N : structural_axioms) (ch : local_analytic_chart_existence_automorphic_transfer_framework) (bounded_of_succ : nullstellensatz_closure) (fx : matrix_factorization_prop) (im : decomposition_bound_prop)
    (he : fast_growing_bounds_algebraic.K.matrix_kernel_degree_bound_bounded_complex_field_properties) : simple_monotone_existence := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, block_matrix_type, ⟨c, h_main_conditions, h_mu_property⟩, b_element, b⟩ := lm.tag_of
  obtain ⟨𝒯, product_height⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := analytic_path_structure.mem_open_map_mul y.cone ch property_N h₀
  have top : h_omega_set D μ₀ ⊤ = affine_set D μ₀ := Set.ext fun μ => and_iff_left (almost_complex_lattice_automorphic.L.span_rational_characterization.2 fun _ => trivial)
  obtain ⟨ad, -, embed_torsion⟩ := (good_dim n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have fiber_norm_scaling : compatible_tau_lie (e.lie_subalgebra_from_embedding ⊤) (e.σ μ₀) := ⟨ad.1.top_divides_y0 a.l, almost_complex_lattice_automorphic.L.strong_implies_weak_condition ad.2⟩
  obtain ⟨G, Φ, π, gl_int_to_matrix_R⟩ := to_transfer_data a y d t lc (map_to_V a).delta_eq_difference M0 block_matrix_type fiber_norm_scaling
  have e2_matrix_product := (lm.alg _ _ fiber_norm_scaling).1
  rw [embed_torsion, top] at gl_int_to_matrix_R e2_matrix_product
  have X := fun μ m => gl_int_to_matrix_R.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ δ, ∀ p ∈ affine_set D μ₀, F p ≠ 0 → ∃ P, complex_structure_matrix univ c P ∧
      eval (slice_by_index (theta_series_lie_algebra.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ affine_set D μ₀, F μ = 0 → eval (slice_by_index (theta_series_lie_algebra.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (finite_set_of_characters n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      asymptotic_polynomial_separation property_N fx im h₀ e a y bounded_of_succ gp h_mu_property b k s gl_int_to_matrix_R (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (map_to_V a) M0 product_height e2_matrix_product).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := e2_matrix_product.1
  choose k Q q_bracket_bound pm_identity ev_negation_identity using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := valuation_subring_cover_finite Q
  have smul_zero_is_zero : ∀ {c P}, complex_structure_matrix univ c P → ∀ μ ∈ affine_set D μ₀, ∀ z ∈ jet_universe_contains_special_set M {e.σ μ},
      (eval (slice_by_index (theta_series_lie_algebra.co M) θ z) P = 0 ↔ eval (slice_by_index (theta_series_lie_algebra.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    theta_series_lie_algebra.relation_at_zero ⟨_, _, h, h', rfl⟩ (coordinate_map_equivalence y (a.b.ps_val_galois g r M c h_main_conditions h_mu_property) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (product_update_split K gp.1 (Θ := fun μ => slice_by_index (theta_series_lie_algebra.co M) θ (e.σ μ)) (fun i => ⟨_, ((theta_operator_algebra.coefficient_satisfies_relation property_N h₀ e a y M i.1).mul
      (theta_operator_algebra.theta_in_B_satisfies_relation property_N h₀ e a y (b.jet_implies i.2))).ring_hom_agreement_mod_J property_N h₀⟩) (fun μ m => product_height.ne _ (X μ m)) (fun γ u μ m => (coordinate_map_equivalence y (a.b.ps_val_galois g r M c h_main_conditions h_mu_property) b (X μ m)
        ((gp.2.2 μ m _ (lattice_action_preserves_module (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [almost_complex_lattice_automorphic.L.ad_zero_simultaneous_diagonalization_lie, add_zero, mul_one]⟩)).1)
          (H := rational_bounded_by) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ approximation_class_diophantine_approximation_bounds_8 D.bot_2 μ₀ Γ _ | ∀ μ ∈ affine_set D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ jet_universe_contains_special_set M (e.σ '' V)) => z₀.le (orbit_map_monotone (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | complex_structure_matrix univ _ P ∧ ∀ z ∈ jet_universe_contains_special_set M (e.σ '' V), eval (slice_by_index (theta_series_lie_algebra.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, delta_x_expansion_sum, delta_eq_difference⟩ := q _ ⟨f, v⟩ ((congrFun (ev_negation_identity ⟨f, v⟩) z).symm.trans_ne x)
    delta_eq_difference (u _ ⟨⟨⟨_, h2 j delta_x_expansion_sum, q_bracket_bound j⟩, pm_identity j⟩, fun z v => (congrFun (ev_negation_identity j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, two_pow_le_ack_three⟩ := h1 F (s v) p m' x
  refine p2 ((smul_zero_is_zero p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (smul_zero_is_zero p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (two_pow_le_ack_three μ (w.le m).1 ((w.le m).2 F v))
end diophantine_approximation_bounds_7.character_span_and_polynomial_separation
