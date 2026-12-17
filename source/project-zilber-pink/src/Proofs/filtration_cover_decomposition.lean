module

public import Proofs.filtration_discrepancy_bounds
public import Proofs.modular_action_finiteness

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace filtration_discrepancy_bounds
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub

section Closed
variable {T : ring_like_structure_on_relation} {ρ : Type} [Fintype ρ]

theorem unit_sub_cover_maps_to_rho_cover (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.vec_single_of_vanishing v ∈ T.C ρ :=
  T.map_preserves _ U h
theorem pow_in_class : T.o ∈ T.C Unit := by
  simpa only [ring_like_structure_on_relation.sub_pow_unit_eq_id] using ring_like_structure_on_relation.pow_in_class (T := T) (ι := Unit)
theorem scaling_commutes_with_vmap (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.nat_poly_bound_growth_bound_predicates t (U.vec_single_of_vanishing v) = (T.nat_poly_bound_growth_bound_predicates t U).vec_single_of_vanishing v :=
  ring_like_structure_on_relation.phi_map_matrix_commutes t _ h
theorem rel_scaling_join_decomposition {P P' V : T.Sub ρ} (hP : T.is_admissible_sub P) (hP' : T.is_admissible_sub P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (h_threshold_pos : 0 ≤ ϑ) : T.rel P' (T.holds_for_small_eta ϑ (P ⊔ V)) =
      T.rel (T.nat_poly_bound_growth_bound_predicates φ P') (P ⊔ (T.nat_poly_bound_growth_bound_predicates φ V ⊔ T.nat_poly_bound_growth_bound_predicates (φ + ϑ) (T.o.pow ρ))) := by
  have ho := ring_like_structure_on_relation.pow_in_class (T := T) (ι := ρ)
  have prime_lift := (T.C ρ).sup_mem hP.1 hV
  rw [ring_like_structure_on_relation.holds_for_small_eta, ← ring_like_structure_on_relation.rel_scaled_by_t φ hP'.1 ((T.C ρ).sup_mem prime_lift (T.power_in_span ϑ _ ho)),
    ring_like_structure_on_relation.sup_shift_lift_convexity φ prime_lift (T.power_in_span ϑ _ ho), ring_like_structure_on_relation.sup_shift_lift_convexity φ hP.1 hV, ← ring_like_structure_on_relation.add_apply_2 φ ϑ ho,
    sup_assoc]
  refine T.rel_meet_congr ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((ring_like_structure_on_relation.strict_mono_iff φ hV ho).2 hVo)
    (ring_like_structure_on_relation.antitone_in_time (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((ring_like_structure_on_relation.strict_mono_iff φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.nat_poly_bound_growth_bound_predicates (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.nat_poly_bound_growth_bound_predicates (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_rel_bounded_by_low_filtration_discrepancy_bounds_3 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.is_admissible_sub (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (v_dvd_p : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (h_threshold_pos : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.nat_poly_bound_growth_bound_predicates (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.holds_for_small_eta ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := ring_like_structure_on_relation.pow_in_class (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.nat_poly_bound_growth_bound_predicates (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.nat_poly_bound_growth_bound_predicates (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have log_height_bound_2 : ∀ i : Fin n, T.rel (P (i + 1)) (T.holds_for_small_eta ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg h_threshold_pos (by positivity)
    have opaque_X_property_from_group_data : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [rel_scaling_join_decomposition (hP i) (hP (i + 1)) (hV i) ((v_dvd_p i).trans (hP _).2.1) hφ h_threshold_pos, hFs,
      sup_comm (F _), T.rel_sup_right_eq_submodule_relation_properties]
    refine T.rel_antitone_right_submodule_relation_properties _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.infl_bound_via _ (mul_nonneg h_threshold_pos (by positivity)) _ (hV j)).trans
          ((v_dvd_p j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((ring_like_structure_on_relation.strict_mono_iff _ (hV j) ho).2 ((v_dvd_p j).trans (hP _).2.1)).trans
            (ring_like_structure_on_relation.antitone_in_time ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (ring_like_structure_on_relation.antitone_in_time (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.infl_bound_via _ (mul_nonneg h_threshold_pos (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => log_height_bound_2 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, telescoping_rel_monotone _ hmono n, h0,
    ← T.rel_sup_right_eq_submodule_relation_properties B]
  exact T.rel_mono_left_modular_lattice_metric_3 hlast _
theorem vmap_le_eval_bound {M : finite_strict_complete_distance.{0} ℚ} (b : sub_module_morphism_entropy_decomposition_determinant M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.conjugate_tau U).vec_single_of_vanishing v ≤ b.conjugate_tau (U.vec_single_of_vanishing fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : normalization_structure} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.modular_action_structure ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem zj_decomposition {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.exact_normal_structure) :
    Z.J s = integrated_counting_function s.v (fun i => Z.F (s.x i)) s.β :=
  ((eval_eq_integral_decomposition Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem zj_minus_delta_bound {s : zeta_measure_structure pair_index_type_entropy_decomposition_determinant ρ κ} (hs : s.is_basis_x path_x.exact_normal_structure) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.nat_poly_bound_growth_bound_predicates (-a) (D.T_structure_bundle.conjugate_tau (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (matrix_image s.v fun i => D.R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.T_structure_bundle.conjugate_tau (scaled_y0_plus_theta s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.is_admissible_sub (A a) := fun a => by rw [hA]; exact (D.T_structure_bundle.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.T_structure_bundle.conjugate_tau.monotone (counting_function_antitone _ _ _ h)
  have rk : ∀ b, D.R.T.rank_in_subset (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      counting_function_with_offset s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [filtration_discrepancy_bounds.volume_function_step_formula, hA, (D.T_structure_bundle.pure _).2]
  have int : Integrable fun b => D.R.T.rank_in_subset (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using integrable_of Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, atom_2⟩ := ring_like_structure_on_relation.exists_minimal_integral pure anti int
  have cost_bound_scaled : n ∈ D.R.T.C ρ := D.R.T.pointwise_bound ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : matrix_image s.v (fun i => D.R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine span_t_le_R_one fun i => ?_
    have hx := hs.1 i
    have csup := D.R.range_subset_upper_bound is_entropy_decomposition_determinant_3 (Z.model.relation_Q_J_Delta_prime_holds hℓ).f_prime_additive (Z.delta_satisfies_condition_modular_action_jacobian_3 hℓ D.R) hx
    have mem : ∀ b, D.R.zero_t (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.uniform_avg_eq_upper _ b hx]
      exact (D.T_structure_bundle.pure _).1.1
    have hn' := D.R.T.power_in_span (s.β i) n cost_bound_scaled
    have r_le_f_r : (D.R.U (s.x i)).vec_single_of_vanishing (fun j => s.v j i) ≤ D.R.T.nat_poly_bound_growth_bound_predicates (s.β i) n := by
      refine map_le_iff_le_comap_2.2 ((csup.2.2 _ (D.R.T.inf_map_2 _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (map_le_iff_le_comap_2.1 ?_))).trans
          inf_le_right)
      change (D.R.T.nat_poly_bound_growth_bound_predicates (-b) (D.R.zero_t (s.x i) b)).vec_single_of_vanishing (fun j => s.v j i) ≤ _
      have col : (D.R.zero_t (s.x i) b).vec_single_of_vanishing (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.uniform_avg_eq_upper _ b hx, hA]
        refine (vmap_le_eval_bound D.T_structure_bundle _ _).trans (D.T_structure_bundle.conjugate_tau.monotone ?_)
        simpa only [add_sub_cancel_right] using
          step_bound_by s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← scaling_commutes_with_vmap (-b) _ (mem b)]
      refine ((ring_like_structure_on_relation.strict_mono_iff _ (unit_sub_cover_maps_to_rho_cover _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, ring_like_structure_on_relation.add_apply_2 _ _ (pure _).1]
      exact (ring_like_structure_on_relation.strict_mono_iff _ (D.R.T.power_in_span _ _ (pure _).1) cost_bound_scaled).2 (sup.2.1 _ ⟨_, rfl⟩)
    have shifted_polynomial_map := (ring_like_structure_on_relation.strict_mono_iff (-s.β i) (unit_sub_cover_maps_to_rho_cover _ (hU i)) hn').2 r_le_f_r
    rw [← ring_like_structure_on_relation.add_apply_2 _ _ cost_bound_scaled, neg_add_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity cost_bound_scaled] at shifted_polynomial_map
    exact (scaling_commutes_with_vmap _ _ (hU i)).ge.trans shifted_polynomial_map
  have h_deformation : matrix_image s.v (fun i => D.R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.span_second_in_B (integer_matrix_condition_implication hs.2) fun i => ring_like_structure_on_relation.eval_of_le_member_in_le _ (D.R.u_maps_to_tangent_line (hs.1 i))
  have hvol : D.R.T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 n = Z.J s := by
    rw [atom_2, zj_decomposition hs, integrated_counting_function]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (matrix_image s.v fun i => D.R.T.nat_poly_bound_growth_bound_predicates (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ h_deformation).2⟩)
      (D.R.T.rel_triangle_ineq _ _ _)
  have e := ring_like_structure_on_relation.as_degree_difference hn h_deformation
  rw [ring_like_structure_on_relation.property_R_monotone_with_params, D.R.T.rel_zero_of_le le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end filtration_discrepancy_bounds
end entropy_decomposition_determinant
