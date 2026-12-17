import Proofs.orbit_growth_bounds
import Proofs.ackermann_growth_bound_2
import Proofs.ackermann_growth_bounds_4

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.lie_submodule_bounds
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness
open fast_growing_bounds_algebraic (fast_growing_structure vanishing_ideal_cone_geometry bounded_integral_element_bounded_integrality growth_param_conditions A)
open approximation_growth_bounds (E)
section
variable {F : ℕ → ℕ} {x i j a b : ℕ}
def L (F : ℕ → ℕ) (x i a : ℕ) : Prop := a ≤ F^[i] x
theorem ack_monotone_add (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ack_succ_right_le_ack_succ_left m (n + k)).trans ((ih (m + 1)).trans_eq (by rw [Nat.add_right_comm]; rfl))
variable (g : fast_growing_structure F)
include g
theorem L.monomial_to_poly (h : L F x i a) (l : i ≤ j := by norm_num) : L F x j a := le_trans h (iterate_F_monotone_diophantine_approximation_bounds_8 g l x)
theorem L.up (h : L F x i a) : L F x (i + 1) (F a) := iterate_F_succ_bound g h
theorem L.a_le_t_minus_invR_times_J (h : L F x i a) : L F x (i + 1) (A 1 a) := ((ackermann_level_ordering (by norm_num) a).trans (g.le a)).trans (h.up g)
theorem L.approx_star (h : L F x i a) (h' : L F x j b) {c : ℕ} (l : ∀ y, a ≤ y → b ≤ y → c ≤ (y + 3) ^ (y + 3)) : L F x (max i j + 1) c :=
  (l _ (h.monomial_to_poly g (le_max_left i j)) (h'.monomial_to_poly g (le_max_right i j))).trans
    (((fast_growing_bounds_algebraic.N.approximate_function _).trans (fast_growing_bounds_algebraic.N.tower_one_lower_bound _)).trans (L.a_le_t_minus_invR_times_J g (le_refl (F^[max i j] x))))
theorem L.proj_omega_action (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a ^ b) := h.approx_star g h' fun y u v =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem L.filter_mul_step (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a * b) := h.approx_star g h' fun y u v =>
  le_trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.ad (h : L F x i a) (h' : L F x j b) : L F x (max i j + 1) (a + b) := h.approx_star g h' fun y u v =>
  le_trans (by nlinarith) (Nat.pow_le_pow_right (n := y + 3) (i := 2) (by omega) (by omega))
theorem L.and_for_large_k (h : L F x i a) : L F x (max i i + 1) a.factorial := le_trans (Nat.factorial_le_pow a) (h.proj_omega_action g h)
theorem fin (hF : ∀ R, growth_param_conditions R → F R ≤ ack 23 R) (pair_set_bounded_dependence_structure : growth_param_conditions x) (i : ℕ) : F^[i] x ≤ ack 24 (x + i) := by
  induction i with
  | zero => exact (lt_ack_right 24 x).le
  | succ i ih =>
    have e : ack 24 (x + (i + 1)) = ack 23 (ack 24 (x + i)) := ack_succ_succ 23 _
    rw [Function.iterate_succ_apply', e]
    exact (g.mono ih).trans (hF _ (le_trans pair_set_bounded_dependence_structure ((Nat.le_add_right x i).trans (lt_ack_right 24 _).le)))
theorem rational_num_bound (hF : ∀ R, growth_param_conditions R → F R ≤ ack 23 R) {s g₀ r R M R₂ δ : ℕ} (hR : R = F (s + 65536)) (l : g₀ + r ≤ R)
    (hM : M = (E 9 (g₀ + 65536) + F R).factorial) (bM : growth_param_conditions M) (h₂ : R₂ = E 95 M + R) (hb : b ≤ (r * r + 1) * M ^ (g₀ + g₀) * F R₂) :
    A 1 (F (A 1 (F (F (A 1 (δ + F (R + M)) + R₂) + R₂) + (b + 65536)) + R₂) + F (R + M)) ≤ ack 26 (δ + s + 1) := by
  have t : δ + s + 65536 + 19 ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (ack_monotone_add 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  have e : ack 26 (δ + s + 1) = ack 25 (ack 26 (δ + s)) := ack_succ_succ 25 _
  rw [e]
  refine le_trans ?_ ((fin g hF (Nat.le_add_left _ (δ + s)) 19).trans (ack_le_ack (by norm_num) t))
  obtain ⟨x, hx⟩ : ∃ x, δ + s + 65536 = x := ⟨_, rfl⟩
  rw [hx]
  have d : L F x 0 δ := show δ ≤ x by omega
  have n : L F x 0 65536 := show 65536 ≤ x by omega
  have n1 : L F x 0 1 := show 1 ≤ x by omega
  have complexity_ratio : L F x 1 R := hR ▸ L.up g (i := 0) (show s + 65536 ≤ x by omega)
  have component_x : L F x 1 g₀ := (Nat.le_of_add_right_le l).trans complexity_ratio
  have ar : L F x 1 r := (Nat.le_of_add_left_le l).trans complexity_ratio
  have a3 : L F x 3 (E 9 (g₀ + 65536)) := iterate_bound_step_diophantine_approximation_bounds_8 g (Nat.le_add_left _ _) ((component_x.ad g n).monomial_to_poly g (j := 2))
  have matrix_M_is_positive : L F x 5 M := hM ▸ ((a3.ad g (complexity_ratio.up g)).and_for_large_k g).monomial_to_poly g
  have iterate_ack_four_le_ack_six : L F x 6 (E 95 M) := iterate_bound_step_diophantine_approximation_bounds_8 g bM matrix_M_is_positive
  have a2 : L F x 7 R₂ := h₂ ▸ (iterate_ack_four_le_ack_six.ad g complexity_ratio).monomial_to_poly g
  have ad_orthogonality : L F x 9 b := le_trans hb ((((((ar.filter_mul_step g ar).ad g n1).filter_mul_step g (matrix_M_is_positive.proj_omega_action g (component_x.ad g component_x))).filter_mul_step g (a2.up g))).monomial_to_poly g (j := 9))
  have a7 : L F x 7 (F (R + M)) := ((complexity_ratio.ad g matrix_M_is_positive).up g).monomial_to_poly g
  have bound_iterated : L F x 13 _ := (((((((d.ad g a7).a_le_t_minus_invR_times_J g).ad g a2).up g).ad g a2).up g)).monomial_to_poly g
  exact (((((((bound_iterated.ad g (ad_orthogonality.ad g n)).a_le_t_minus_invR_times_J g).ad g a2).up g).ad g a7).a_le_t_minus_invR_times_J g)).monomial_to_poly g (j := 19)
end
open Matrix almost_complex_lattice_automorphic automorphic_transfer_framework
variable {n R R' : ℕ} {D : theta_structure_torus_fourier_theta_series n} {μ₀ : vec_2 n ℂ} {Γ : Subgroup (gl_int n)}
theorem ht {x : Fin n → ℚ} (h : rational_bounded_by R x) (l : R ≤ R') : rational_bounded_by R' x := fun i => ⟨(h i).1.trans l, (h i).2.trans l⟩
theorem predicate_monotone_in_radius_v2 {V} (h : involutive_structure D μ₀ Γ R V) (l : R ≤ R') : involutive_structure D μ₀ Γ R' V := h.imp fun _ t => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := t.1 m; ⟨k, a.trans l, s, f, fun χ o => ⟨ht (b χ o).1 l, (b χ o).2⟩, c⟩, t.2⟩
theorem property_C_monotone {C C' : ℕ → ℕ} (h : bounded_finiteness_of_irreducible_components D μ₀ Γ C) (l : ∀ δ, C δ ≤ C' δ) : bounded_finiteness_of_irreducible_components D μ₀ Γ C' := fun V v => ⟨(h V v).1, fun δ c =>
  let ⟨a, b, d⟩ := (h V v).2 δ c; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z => ⟨predicate_monotone_in_radius_v2 z.1 (l δ), z.2⟩⟩⟩
theorem property_R_monotone (h : choice_admissibility D R) (l : R ≤ R') : choice_admissibility D R' := ⟨h.1.trans l, fun i j k => (h.2.1 i j k).trans (Nat.cast_le.2 l), ht h.2.2.1 l,
  h.2.2.2.trans (Submodule.span_mono fun _ m => ⟨m.1, ht m.2 l⟩)⟩
theorem property_R_monotone_with_params (h : witt_eval2_map_commute D μ₀ Γ R) (l : R ≤ R') : witt_eval2_map_commute D μ₀ Γ R' := ⟨h.1, h.2.imp fun _ a => ⟨a.1.trans l, a.2⟩⟩
theorem property_z_monotone_in_R {K : Type} [CommRing K] {z : K} (h : vanishing_ideal_cone_geometry R z) (l : R ≤ R') : vanishing_ideal_cone_geometry R' z :=
  let ⟨P, a, b, c, d⟩ := h; ⟨P, a, b.trans l, fun i => (c i).trans (Int.ofNat_le.2 l), d⟩
theorem sd {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D R) (l : R ≤ R') : bounded_integral_element_bounded_integrality D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun j => property_z_monotone_in_R (h.2.2 j) l⟩
theorem property_B_monotone_in_R {g : ℕ} {B : augmented_filter_structure g} (h : basis_good_condition B R) (l : R ≤ R') : basis_good_condition B R' := ⟨sd h.1 l, sd h.2.1 l, sd h.2.2.1 l, fun x y z => property_z_monotone_in_R (h.2.2.2 x y z) l⟩
theorem property_embedding_monotone_in_R {g r : ℕ} {B : augmented_filter_structure g} {𝔲 : theta_series_lie_algebra.Sub r} {e : embedding_data_automorphic_transfer_framework D μ₀ r B 𝔲} (h : good_parameters_condition e R) (l : R ≤ R') : good_parameters_condition e R' :=
  let ⟨a, b, c, d, f, i⟩ := h
  ⟨property_R_monotone a l, b.trans l, property_B_monotone_in_R c l, fun x y => property_z_monotone_in_R (d x y) l, fun x y z => property_z_monotone_in_R (f x y z) l,
    i.trans (Submodule.span_mono fun _ m => ⟨m.1, m.2.imp fun _ k => ⟨fun x y => (k.1 x y).trans (Nat.cast_le.2 l), k.2⟩⟩)⟩
theorem card_bound_finite_set (g r M : ℕ) : Fintype.card (theta_series_lie_algebra.coefficient_sum_type g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem rational_vector_in_submodule : iterated_bound_conclusion := fun lm main_growth_bound_from_scalar_valuation auxiliary_result sat fintype_index F S g1 hF nm emb grp from_a all n D μ₀ Γ s h₀ h₁ h₂ => by
  have to_onnf_abbrev : fast_growing_structure F := g1.tofast_growing_structure
  have lt := F_strictly_exceeds_identity to_onnf_abbrev
  obtain ⟨g, r, B, 𝔲, e, s1⟩ := emb n D μ₀ h₀ (s + 65536) (Nat.le_add_left _ _) (property_R_monotone h₁ (Nat.le_add_right _ _))
  have height_zero_real := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 height_zero_real
  obtain ⟨M, hM⟩ : ∃ M, M = (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have lv : ∀ k ≤ 9, good_triples_height.OpSubgroupStructure k g M := fun k l => ⟨(Nat.factorial_pos _).trans_eq hM.symm,
    (Nat.factorial_dvd_factorial ((approximation_growth_bounds.E_mono_left l _).trans (Nat.le_add_right _ _))).trans hM.symm.dvd⟩
  have lR := (lt R).le
  have m0 := (lv 9 le_rfl).1
  have ad_J_is_idempotent_cubed : 3 ∣ M := (Nat.dvd_factorial (by norm_num) (by omega)).trans hM.symm.dvd
  have bM : growth_param_conditions M := le_trans (show 65536 ≤ E 9 (g + 65536) + F R by omega) ((Nat.self_le_factorial _).trans_eq hM.symm)
  obtain ⟨Λ, gp, i_two_ge_one⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0
    ((Nat.factorial_dvd_factorial (Nat.le_add_left _ _)).trans hM.symm.dvd)
  obtain ⟨R₂, h2⟩ : ∃ R₂, R₂ = E 95 M + R := ⟨_, rfl⟩
  have choice_q_H_pi_bound : R ≤ R₂ := by omega
  have double_poly_map : M ≤ R₂ := (approximation_growth_bounds.E_geq_R_monotone_lower_bound 95 M).trans (by omega)
  have s2 := property_embedding_monotone_in_R s1 choice_q_H_pi_bound
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 ad_J_is_idempotent_cubed).1
  obtain ⟨group_span_via_action, mp, du⟩ := auxiliary_result n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨bounded_of_succ, up⟩ := du _ (from_a n D μ₀ h₀ g r B 𝔲 e R₂ M Λ s2 (lv 9 le_rfl) double_poly_map gp)
  obtain ⟨𝒯, product_height⟩ := L.mod
  have monomial_to_poly : Monotone fun δ => F (δ + R₂) := fun _ _ l => to_onnf_abbrev.mono (by omega)
  have r1 : R ≤ F (R + M) := (Nat.le_add_right _ _).trans (lt _).le
  have k := main_growth_bound_from_scalar_valuation n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ _ gp.1 product_height group_span_via_action mp (Nat.le_add_left _ _)
    (Nat.le_add_right _ _) monomial_to_poly (fun x => (Nat.le_add_right _ _).trans (lt _).le) bounded_of_succ up
    (all g r M R₂ B (lv 9 le_rfl) ⟨by omega, s2.2.1⟩ s2.2.2.1)
  refine property_C_monotone (fintype_index n D μ₀ h₀ Λ Γ _ _ ((Nat.le_add_left _ _).trans (height_zero_real.trans r1)) (property_R_monotone s1.1 r1) i_two_ge_one (property_R_monotone_with_params h₂ (by omega))
    (fun _ _ l => monomial_to_poly (ack_mono_right 6 (Nat.add_le_add_right (monomial_to_poly (monomial_to_poly l)) _)))
    (sat n D μ₀ h₀ Λ _ gp.1 k)) fun δ => rational_num_bound to_onnf_abbrev hF hR.symm s1.2.1 hM bM h2 ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (card_bound_finite_set _ _ _) (nm.nm _ M R₂ s2.2.2.1.1 ⟨m0, ad_J_is_idempotent_cubed, double_poly_map⟩).r
end diophantine_approximation_bounds_7.lie_submodule_bounds
