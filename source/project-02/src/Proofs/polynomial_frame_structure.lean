import Proofs.group_action_induction
import Proofs.local_resolution_config
import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open Order group_cocycle_and_valuation_axioms root_continuation_monodromy Complex

variable {k d n : ℕ}

def pair_multiset_count (D : ℕ) (u : resolution_configuration_properties k d n) (i : Fin D) : ℂ := (pad_with_N u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev approximation_conditions_one_point_action_gl_transform (k d n : ℕ) : Type := {u : resolution_configuration_properties k d n // u.good_function_structure_probabilistic_independence_bounds}

def approximation_conditions_one_point_action_gl_transform.def_X (u : approximation_conditions_one_point_action_gl_transform k d n) : root_continuation_monodromy.good_function_structure_probabilistic_independence_bounds k d := ⟨u.1.1, u.2.1⟩

def right_limit_tendsto_condition (S : Frame k d) (u : integral_data k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def polynomial_analytic_separable_property : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (pair_multiset_count D : resolution_configuration_properties k d n → _) univ ∧
  ∀ u : resolution_configuration_properties k d n, pad_with_N (pair_multiset_count D u) = pad_with_N u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.good_function_structure_probabilistic_independence_bounds → (pad_with_N (pair_multiset_count D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), pad_with_N (pair_multiset_count D u) = ∏ i, (X - C (y i)) →
      pad_with_N (pair_multiset_count D (u.loc_scale κ)) = ∏ i, (X - C (κ ^ k * y i))

def scalar_action_property : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × resolution_configuration_properties k d n => w.2.loc_scale w.1) univ ∧
  ∀ (u : resolution_configuration_properties k d n) (κ : ℂ), u.loc_scale 1 = u ∧ (∀ κ', u.loc_scale (κ' * κ) = (u.loc_scale κ).loc_scale κ') ∧
    (κ ≠ 0 → ((u.loc_scale κ).sub_equiv_mapped_inductive ↔ u.sub_equiv_mapped_inductive) ∧ ((u.loc_scale κ).good_function_structure_probabilistic_independence_bounds ↔ u.good_function_structure_probabilistic_independence_bounds) ∧ ((u.loc_scale κ).not_algebraically_independent_wrt_bound ↔ u.not_algebraically_independent_wrt_bound)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → resolution_configuration_properties k d n, resolution_configuration_properties.separation_condition_fiber_polynomial_separation (fun s => (v s).loc_scale κ) → resolution_configuration_properties.separation_condition_fiber_polynomial_separation v)

def unique_limit_local_constancy : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : integral_data k d), 0 < k → ∀ z ∈ u.def_X univ,
  (∃! v, right_limit_tendsto_condition S u z v) ∧ ∀ v, right_limit_tendsto_condition S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.def_X univ →
    ∀ v', right_limit_tendsto_condition S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, ext_is_good w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure extended_frame_structure (k d n : ℕ) extends main_prop_structure k (d + 2) where
  R' : braid_monodromy_data (d + n + 2)
  all : approximation_conditions_one_point_action_gl_transform k (d + 2) n → finite_dg_structure (d + n + 2)
  all_eq : ∀ u, (all u).1 = pair_multiset_count _ u.1
  j : approximation_conditions_one_point_action_gl_transform k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : approximation_conditions_one_point_action_gl_transform k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : approximation_conditions_one_point_action_gl_transform k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.def_X.valid_frame_to_embedding i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, right_limit_tendsto_condition S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, derivation_extension_property_derivation_valuation_extension (j u) (ε u.def_X) (ε' u)

def extended_frame_existence : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (extended_frame_structure k d n)

open Classical in
def continuity_and_partition_conditions : Prop := ∀ (k d n : ℕ) (Q : extended_frame_structure k d n), Continuous Q.all ∧ ∀ u, transitivity_property (Q.ε' u) ∧
  (∀ v, ¬ring_like_structure_on_relation (Q.ε u.def_X) .univ v ∧ ¬ring_like_structure_on_relation (Q.ε' u) .univ v) ∧ ∀ a b h v, ext_is_good u.1.1 a b h → Q.S.M u.1.1 a b h v =
    transport_vertex (Q.ε' u) v (involution_of_finset {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def local_trivialization_and_periodic_lift : Prop := ∀ (k d n : ℕ) (Q : extended_frame_structure k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, perm_preserves_agreement_sets (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n) φ,
    Continuous x → monodromy_around_circle Q.R'.K (Q.all ∘ x) φ → perm_preserves_agreement_sets φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def extended_frame_structure.Val_valid_encoding_pair (Q : extended_frame_structure k d n) (A : dynamical_system_data (approximation_conditions_one_point_action_gl_transform k (d + 2) n)) (Ω : Set (approximation_conditions_one_point_action_gl_transform k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → approximation_conditions_one_point_action_gl_transform k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → monodromy_around_circle Q.R'.K (Q.all ∘ x) φ → has_lift_with_monodromy A x g →
    (g = 1 ↔ is_g_invariant_measurable φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), twisted_all_steps_in_complement (Q.ε' (x 0)) .univ v w →
      φ w = (involution_of_finset .univ ^ (k * l))⁻¹ * w * involution_of_finset .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def every_point_has_clopen_cover : Prop := ∀ (k d n : ℕ) (Q : extended_frame_structure k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.Val_valid_encoding_pair A Ω v

def reduction_candidate_def (u : resolution_configuration_properties k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := is_valid_configuration u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def exponential_approximation_exists : Prop := ∀ (k d n : ℕ) (u : resolution_configuration_properties k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  reduction_candidate_def (u.loc_scale (exp (η * I))) L a β

def monotone_column_assignment (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def path_column_invariance : Prop := ∀ (d : ℕ) (R : braid_monodromy_data d) (x : ℝ → finite_dg_structure d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', monotone_column_assignment (R.y (x θ)) L a col') → monotone_column_assignment (R.y (x 0)) L a col → monodromy_around_circle R.K x φ → ∀ t,
    φ (involution_of_finset {i | col i ≤ t}) = involution_of_finset {i | col i ≤ t} ∧ φ (involution_of_finset {i | col i = t}) = involution_of_finset {i | col i = t}

def witt_congruence_pair (P : ∀ {k d n : ℕ}, extended_frame_structure k d n → resolution_configuration_properties k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → approximation_conditions_one_point_action_gl_transform k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : extended_frame_structure k d n) u₀ L a β, reduction_candidate_def u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def column_compatibility_property : Prop := witt_congruence_pair fun Q u₀ L a β u => (∃ col, monotone_column_assignment (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, monotone_column_assignment (Q.R'.y (Q.all u)) L a col → coordinate_interval_assignment Q.R u.def_X L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.is_normalized_x (β t) ↔ ∀ v, ring_like_structure_on_relation (Q.ε u.def_X) {i | col (Q.j u i) = t} v)

def column_fiber_equality_property : Prop := witt_congruence_pair fun Q u₀ L a _ u => ∀ col t i i', monotone_column_assignment (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ sub_2 {p | col p = t}, transport_vertex (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def separable_fiber_equality_property : Prop := witt_congruence_pair fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def column_membership_equivalence_property : Prop := witt_congruence_pair fun Q u₀ L a _ u => ∀ col, monotone_column_assignment (Q.R'.y (Q.all u)) L a col →
  (u₀.sub_equiv_mapped_inductive → ∀ p v, ring_like_structure_on_relation (Q.ε' u) (transport_object col p) v) ∧ (u₀.not_algebraically_independent_wrt_bound → (∀ p v, ring_like_structure_on_relation (Q.ε' u) (transport_object col p) v) → u₀.sub_equiv_mapped_inductive)

def asymptotic_column_power_property : Prop := ∀ (k d n : ℕ) (Q : extended_frame_structure k d n) (u : ℂ → resolution_configuration_properties k (d + 2) n) L a β v, ContinuousAt u 0 →
  reduction_candidate_def (u 0) L a β → ¬resolution_configuration_properties.separation_condition_fiber_polynomial_separation u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → monotone_column_assignment (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, twisted_all_steps_in_complement (Q.ε' w) .univ v (involution_of_finset .univ ^ l * involution_of_finset {p | col p ≤ t})

def clopen_property_local_scheme (P : ∀ {k d n : ℕ}, dynamical_system_data (approximation_conditions_one_point_action_gl_transform k d n) → Set (approximation_conditions_one_point_action_gl_transform k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : extended_frame_structure k d n) A Ω v, Q.Val_valid_encoding_pair A Ω v → P A Ω

def trivial_monodromy_property : Prop := clopen_property_local_scheme fun {k d n} A Ω => ∀ u₀ : resolution_configuration_properties k d n, u₀.sub_equiv_mapped_inductive → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → has_lift_with_monodromy A x g → g = 1

def periodic_path_invariance : Prop := clopen_property_local_scheme fun {k d n} A Ω => ∀ (H : ℝ × ℂ → resolution_configuration_properties k d n) x x' g, Continuous H →
  (∀ w, (H w).sub_equiv_mapped_inductive) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).good_function_structure_probabilistic_independence_bounds}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → has_lift_with_monodromy A x g →
    x' 0 ∈ Ω ∧ has_lift_with_monodromy A x' g

def analytic_loop_winding_shift : Prop := clopen_property_local_scheme fun {k d n} A Ω => ∀ (u : ℂ → resolution_configuration_properties k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬resolution_configuration_properties.separation_condition_fiber_polynomial_separation u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).loc_scale (circleMap 0 r θ ^ e)) → has_lift_with_monodromy A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def nontrivial_monodromy_forces_nonunit : Prop := clopen_property_local_scheme fun {k d n} A Ω => ∀ u : ℂ → resolution_configuration_properties k d n, AnalyticAt ℂ u 0 → (u 0).not_algebraically_independent_wrt_bound →
  ¬(u 0).sub_equiv_mapped_inductive → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).good_function_structure_probabilistic_independence_bounds) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → has_lift_with_monodromy A x g → g ≠ 1

def valuation_of_meromorphic_section : Prop := clopen_property_local_scheme fun {k d n} A Ω => ∀ (y : ℂ → approximation_conditions_one_point_action_gl_transform k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → resolution_configuration_properties.full_reduction_structure_axioms (fun s => (y s).1) N e u →
    A.subadditive_monotone_function_weight_system_pairing_2 y (A.has_linear_cocycle (-(e / N))) ∧ A.subadditive_monotone_function_weight_system_pairing_2 y fun g => g = 1 ↔ e = 0 ∧ (u 0).sub_equiv_mapped_inductive

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
