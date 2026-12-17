import Proofs.braid_monodromy_data

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open Order group_cocycle_and_valuation_axioms Complex

def has_lift_with_monodromy {B : Type} [TopologicalSpace B] (A : dynamical_system_data B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def monodromy_axioms : Prop := ∀ (B : Type) [TopologicalSpace B] (A : dynamical_system_data B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → has_lift_with_monodromy A x g) ∧
    (Function.Periodic x (2 * Real.pi) → has_lift_with_monodromy A x g → ∀ (ω : ℝ) (n : ℕ), has_lift_with_monodromy A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → has_lift_with_monodromy A (fun θ => x (θ, 0)) g →
    has_lift_with_monodromy A (fun θ => x (θ, 1)) g

def induced_covering_space : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : dynamical_system_data B) (y : X → B),
  Continuous y → ∃ A' : dynamical_system_data X, ∀ σ, (∀ m, A.subadditive_monotone_function_weight_system_pairing_2 (y ∘ σ) (A.has_linear_cocycle m) → A'.subadditive_monotone_function_weight_system_pairing_2 σ (A'.has_linear_cocycle m)) ∧
    ∀ p : Prop, (A.subadditive_monotone_function_weight_system_pairing_2 (y ∘ σ) fun g => g = 1 ↔ p) → A'.subadditive_monotone_function_weight_system_pairing_2 σ fun g => g = 1 ↔ p

abbrev good_function_structure_probabilistic_independence_bounds (k d : ℕ) : Type := {u : integral_data k d // u.good_function_structure_probabilistic_independence_bounds}

variable {k d : ℕ}

def good_function_structure_probabilistic_independence_bounds.valid_frame_to_embedding (u : good_function_structure_probabilistic_independence_bounds k d) : finite_dg_structure d := ⟨u.1.2, u.2.2⟩

open Classical in
def braid_monodromy_data.at (R : braid_monodromy_data d) (u : good_function_structure_probabilistic_independence_bounds k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.valid_frame_to_embedding i ∈ O}

def frame_ramification_condition (R : braid_monodromy_data d) (S : Frame k d) (u : good_function_structure_probabilistic_independence_bounds k d) (ε : Fin d → Sym2 (Fin k)) : Prop := is_transitive_swap_config ε ∧
  (∀ i, ¬(u.1.F (R.y u.valid_frame_to_embedding i)).Separable) ∧ ∀ a b h v, ext_is_good u.1 a b h →
    S.M u.1 a b h v = transport_vertex ε v (involution_of_finset (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def ramification_existence : Prop := ∀ (k d : ℕ) (R : braid_monodromy_data (d + 2)) (S : Frame k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)), 0 < k →
  ∃ ε, frame_ramification_condition R S u ε

structure main_prop_structure (k d : ℕ) where
  R : braid_monodromy_data d
  S : Frame k d
  ε : good_function_structure_probabilistic_independence_bounds k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, frame_ramification_condition R S u (ε u)
  pos : 0 < k
  genus_2 : k ≤ d

def local_trivialization_and_monodromy_condition : Prop := ∀ (k d : ℕ) (Q : main_prop_structure k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, perm_preserves_agreement_sets (Q.R.K u.valid_frame_to_embedding u'.valid_frame_to_embedding) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → good_function_structure_probabilistic_independence_bounds k (d + 2)) φ,
    Continuous x → monodromy_around_circle Q.R.K (fun θ => (x θ).valid_frame_to_embedding) φ → perm_preserves_agreement_sets φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def main_prop_structure.Val_valid_encoding_pair (Q : main_prop_structure k d) (A : dynamical_system_data (good_function_structure_probabilistic_independence_bounds k d)) (Ω : Set (good_function_structure_probabilistic_independence_bounds k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → good_function_structure_probabilistic_independence_bounds k d) φ g, Continuous x → x 0 ∈ Ω → monodromy_around_circle Q.R.K (fun θ => (x θ).valid_frame_to_embedding) φ → has_lift_with_monodromy A x g →
    (g = 1 ↔ is_g_invariant_measurable φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), twisted_all_steps_in_complement (Q.ε (x 0)) .univ v w →
      φ w = (involution_of_finset .univ ^ (k * n))⁻¹ * w * involution_of_finset .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def local_clopen_existence : Prop := ∀ (k d : ℕ) (Q : main_prop_structure k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.Val_valid_encoding_pair A Ω v

def is_valid_configuration (u : integral_data k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (pad_with_N u.2).IsRoot T → ∃ t < L, T = β t

def root_separation_after_rotation : Prop := ∀ (k d : ℕ) (u : integral_data k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  is_valid_configuration (integral_data.loc_scale (exp (η * I)) u) L a β

def coordinate_interval_assignment (R : braid_monodromy_data d) (u : good_function_structure_probabilistic_independence_bounds k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.valid_frame_to_embedding i).re ∈ Ioo (a (col i)) (a (col i + 1))

def local_deformation_and_multiplicity : Prop := ∀ (k d : ℕ) (Q : main_prop_structure k (d + 2)) (u₀ : integral_data k (d + 2)) L a β, is_valid_configuration u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.is_normalized_x T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : good_function_structure_probabilistic_independence_bounds k (d + 2), u.1 ∈ O → ∃ col, coordinate_interval_assignment Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (pad_with_N u₀.2).rootMultiplicity (β t) ∧
      u₀.local_component_count (β t) (orbit_cardinality (Q.ε u) {i | col i = t}) ∧ (u₀.is_normalized_x (β t) ↔ ∀ v, ring_like_structure_on_relation (Q.ε u) {i | col i = t} v)

def monodromy_preserves_filtration : Prop := ∀ (k d : ℕ) (R : braid_monodromy_data d) (x : ℝ → good_function_structure_probabilistic_independence_bounds k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', coordinate_interval_assignment R (x θ) L a col') → coordinate_interval_assignment R (x 0) L a col →
  monodromy_around_circle R.K (fun θ => (x θ).valid_frame_to_embedding) φ → ∀ t,
    φ (involution_of_finset {i | col i ≤ t}) = involution_of_finset {i | col i ≤ t} ∧ φ (involution_of_finset {i | col i = t}) = involution_of_finset {i | col i = t}

def norm_axiomatization_property : Prop := ∀ (k d : ℕ) (u : integral_data k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.good_function_structure_probabilistic_independence_bounds →
  (∀ z ∈ u.def_X O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.def_X univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(pad_with_N u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.def_X O, e z = ∑ a, f z.1 a * b z a

def branch_separation_bound : Prop := ∀ (k d : ℕ) (Q : main_prop_structure k (d + 2)) (u : ℂ → integral_data k (d + 2)) L a β t b, ContinuousAt u 0 →
  is_valid_configuration (u 0) L a β → t < L → integral_data.base_change_fiber_data u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) (col : _), w.1 = u s ∧
    coordinate_interval_assignment Q.R w L a col ∧ ∀ v, ∀ g ∈ sub_2 {i | col i = t}, ∃ n : ℕ,
      transport_vertex (Q.ε w) v g = transport_vertex (Q.ε w) v (involution_of_finset {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).def_X (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).def_X (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).def_X (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def eventual_filtration_membership : Prop := ∀ (k d : ℕ) (Q : main_prop_structure k (d + 2)) (u : ℂ → integral_data k (d + 2)) L a β v, ContinuousAt u 0 →
  is_valid_configuration (u 0) L a β → ¬integral_data.separation_condition_fiber_polynomial_separation u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : good_function_structure_probabilistic_independence_bounds k (d + 2)) col, w.1 = u s →
    coordinate_interval_assignment Q.R w L a col → ∃ n t : ℕ, twisted_all_steps_in_complement (Q.ε w) .univ v (involution_of_finset .univ ^ n * involution_of_finset {j | col j ≤ t})

def property_transfer_via_clopen (P : ∀ {k d : ℕ}, dynamical_system_data (good_function_structure_probabilistic_independence_bounds k d) → Set (good_function_structure_probabilistic_independence_bounds k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : main_prop_structure k (d + 2)) A Ω v, Q.Val_valid_encoding_pair A Ω v → P A Ω

def local_triviality_property_root_continuation_monodromy : Prop := property_transfer_via_clopen fun {k d} A Ω => ∀ u₀ : integral_data k d, u₀.sub_equiv_mapped_inductive → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → has_lift_with_monodromy A x g → g = 1

def boundary_invariance_property : Prop := property_transfer_via_clopen fun {k d} A Ω => ∀ (H : ℝ × ℂ → integral_data k d) x x' g, Continuous H → (∀ w, (H w).sub_equiv_mapped_inductive) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).good_function_structure_probabilistic_independence_bounds}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → has_lift_with_monodromy A x g → x' 0 ∈ Ω ∧ has_lift_with_monodromy A x' g

def cochain_shift_property : Prop := property_transfer_via_clopen fun {k d} A Ω => ∀ (u : ℂ → integral_data k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬integral_data.separation_condition_fiber_polynomial_separation u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = integral_data.loc_scale (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    has_lift_with_monodromy A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def nontrivial_winding_property : Prop := property_transfer_via_clopen fun {k d} A Ω => ∀ u : ℂ → integral_data k d, AnalyticAt ℂ u 0 → ¬(u 0).sub_equiv_mapped_inductive →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).good_function_structure_probabilistic_independence_bounds) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    has_lift_with_monodromy A x g → g ≠ 1

def analytic_continuation_property_root_continuation_monodromy : Prop := property_transfer_via_clopen fun {k d} A Ω => ∀ (y : ℂ → good_function_structure_probabilistic_independence_bounds k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → integral_data.full_reduction_structure_axioms (fun s => (y s).1) N e u → ¬integral_data.separation_condition_fiber_polynomial_separation u →
    A.subadditive_monotone_function_weight_system_pairing_2 y (A.has_linear_cocycle (-(e / N))) ∧ A.subadditive_monotone_function_weight_system_pairing_2 y fun g => g = 1 ↔ e = 0 ∧ (u 0).sub_equiv_mapped_inductive

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
