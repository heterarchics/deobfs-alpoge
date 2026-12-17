import Proofs.ackermann_iterate_monotone
import Proofs.constructible_curve_infimum

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
open almost_complex_lattice_automorphic
variable {m m' i i' : ℕ} {F G : Sc} {X : Sc → Prop} {S : zeta_measure_structure}
theorem iterate_zero_eq_id (G : Sc) : iterate_99^[0] G = G := rfl
theorem i_two_ge_one (G : Sc) : iterate_99^[1] G = iterate_99 G := by rw [Function.iterate_one]
theorem inv_gamma_mul_eq_one (G : Sc) : iterate_99^[2] G = iterate_99 (iterate_99 G) := by rw [Function.iterate_succ_apply', i_two_ge_one]
theorem iterate_three_eq_compose (G : Sc) : iterate_99^[3] G = iterate_99 (iterate_99 (iterate_99 G)) := by rw [Function.iterate_succ_apply', inv_gamma_mul_eq_one]
theorem iterate_four_eq_compose (G : Sc) : iterate_99^[4] G = iterate_99 (iterate_99 (iterate_99 (iterate_99 G))) := by rw [Function.iterate_succ_apply', iterate_three_eq_compose]
theorem period_domain_seminorm_axiom_bundle.approx_star (k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = iterate_99^[k] G) (h : ∀ F, fast_growing_structure F → B m ≤ F → X (T (iterate_99^[i] F))) : period_domain_seminorm_axiom_bundle m (k + i) X :=
  .sc_from_ack k fun F g l => e _ ▸ h F g l
theorem period_domain_seminorm_axiom_bundle.coprimality_of_Z_up (h : period_domain_seminorm_axiom_bundle m i X) (g : fast_growing_structure F) (l : B m' ≤ F) (i' k : ℕ) (T : Sc → Sc) (e : ∀ G, T G = iterate_99^[k] G) (a : m ≤ m' := by decide)
    (b : i ≤ k + i' := by decide) : X (T (iterate_99^[i'] F)) := by
  rw [e, ← Function.iterate_add_apply]; exact h.at g l _ a b
theorem period_domain_seminorm_axiom_bundle.linear_map_rat_smul (M : subadditive_monotone_function_weight_system_pairing_3 X) (k j : ℕ) (T : Sc → Sc) (e : ∀ G, T G = iterate_99^[k] (fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99^[j] G)))
    (h : ∀ F, fast_growing_structure F → B m ≤ F → X (T (iterate_99^[i] F))) (a : 6 ≤ m := by decide) (b : j + i ≤ 999 := by decide) : period_domain_seminorm_axiom_bundle (m + 1) k X :=
  .one_le_pow_2 M k (fun g => by rw [Function.iterate_add_apply, ← e]; exact h _ g le_rfl) a b
theorem period_domain_seminorm_axiom_bundle.shifted_finsupp_construction (h : ∀ F G, fast_growing_structure F → B m ≤ F → (∀ R, fast_growing_bounds_algebraic.one_le_pow_2 (iterate_99 (iterate_99^[i] F)) R ≤ G R) → X G) (a : 6 ≤ m := by decide)
    (b : i + 1 ≤ 999 := by decide) : period_domain_seminorm_axiom_bundle (m + 1) 0 X := fun G _ l =>
  h _ G (iterated_ack_monotone_for_large_m a) le_rfl (by have := (iterate_B_le_ack_iterate_5 a b).B.trans l; rwa [Function.iterate_succ_apply'] at this)
theorem use {P : Prop} (m : ℕ) (h : ∀ F, F = B m → fast_growing_structure F → B m ≤ F → P) (a : 6 ≤ m := by decide) : P := h _ rfl (iterated_ack_monotone_for_large_m a) le_rfl

theorem monotone_nat_index {K : Type} [CommRing K] {a b : ℕ} {z : K} (h : vanishing_ideal_cone_geometry a z) (l : a ≤ b) : vanishing_ideal_cone_geometry b z :=
  let ⟨P, p, d, c, e⟩ := h; ⟨P, p, d.trans l, fun i => (c i).trans (by exact_mod_cast l), e⟩
theorem monotone_field_index {K α : Type} [Field K] {T : section_retraction_structure K} [derivation_basis_structure K α] {a b : ℕ} {P : T.W → α → Prop} (h : invariant_under_equivalence T a P) (l : a ≤ b) : invariant_under_equivalence T b P :=
  fun w x w' x' e => h w x w' x' fun P Q p q => e P Q ⟨p.1.trans l, fun μ => monotone_nat_index (p.2 μ) l⟩ ⟨q.1.trans l, fun μ => monotone_nat_index (q.2 μ) l⟩
theorem sd_bounded_by_dim {D : data_bundle_almost_complex_lattice_automorphic} {a b : ℕ} (h : bounded_integral_element_bounded_integrality D a) (l : a ≤ b) : bounded_integral_element_bounded_integrality D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (by exact_mod_cast l)⟩, fun j => monotone_nat_index (h.2.2 j) l⟩
theorem monotone_function_bound (h : uniform_filtration_lift_structure F S) (l : ∀ R, growth_param_conditions R → F R ≤ G R) : uniform_filtration_lift_structure G S :=
  ⟨fun D M R s v => let n := h.nm D M R s v; let e := l R s.1
    ⟨n.r.trans e, n.bs.imp fun _ k => ⟨k.1.trans e, k.2⟩, n.one, monotone_nat_index n.ζ e, n.sc⟩,
   fun D D' α z M M' R s s' v v' a b c => monotone_field_index (h.to_onnf_abbrev D D' α z M M' R s s' v v' a b c) (l R s.1)⟩

def efficient_domain_existence (S : zeta_measure_structure) : Prop := uniform_filtration_lift_structure ackermann_13 S ∧ ∀ D, is_constructible_curve (S.C D)
theorem main_application_U (h : period_domain_seminorm_axiom_bundle m i exists_auxiliary_structure) (a : 6 ≤ m ∧ m ≤ 11 := by decide) (b : i ≤ 999 := by decide) : exists_auxiliary_structure ackermann_13 :=
  (h _ (iterated_ack_monotone_for_large_m a.1) le_rfl).imp fun _ n => monotone_function_bound n fun R r => (fin a.1 b R r).trans (ack_mono_left R (by omega))
theorem multilinear_component_sum (n : efficient_domain_existence S) : period_domain_seminorm_axiom_bundle 13 0 fun F => uniform_filtration_lift_structure F S := fun _ _ l => monotone_function_bound n.1 fun R _ => (ack_le_bounding_function 13 R).trans (l R)
theorem ad_cubic_commute : period_domain_seminorm_axiom_bundle 13 0 fast_growing_extends_ackermann := fun _ g l => ⟨g, fun R => (ack_le_bounding_function 13 R).trans (l R)⟩
theorem idx_2 (e : F = B m) (i : ℕ) (a : 6 ≤ m ∧ m ≤ 16 := by decide) (b : i ≤ 999 := by decide) (R : ℕ) (r : growth_param_conditions R) :
    iterate_99^[i] F R ≤ ack 18 R := e ▸ (fin a.1 b R r).trans (ack_mono_left R (by omega))
end fast_growing_bounds_algebraic.J
