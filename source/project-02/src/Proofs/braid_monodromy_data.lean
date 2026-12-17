import Proofs.fiber_polynomial_roots
import Proofs.monodromy_covering_lift_2
import Proofs.cocycle_artin_hasse

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open Order group_cocycle_and_valuation_axioms Complex

def cocycle_condition_root_continuation_monodromy {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def monodromy_around_circle {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, cocycle_condition_root_continuation_monodromy K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def braid_group_monodromy_axiom : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), cone_ring_condition K →
  (∀ x : ℝ → B, Continuous x → (∃! g, monodromy_around_circle K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → monodromy_around_circle K x g →
    ∀ n : ℤ, monodromy_around_circle K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → monodromy_around_circle K (fun θ => x (θ, 0)) g →
    monodromy_around_circle K (fun θ => x (0, θ)) g' → Commute g g' ∧ monodromy_around_circle K (fun θ => x (θ, θ)) (g' * g)

abbrev finite_dg_structure (d : ℕ) : Type := {b : Fin d → ℂ // (pad_with_N b).Separable}

structure braid_monodromy_data (d : ℕ) where
  y : finite_dg_structure d → Fin d → ℂ
  π : finite_dg_structure d → finite_dg_structure d → Perm (Fin d)
  K : finite_dg_structure d → finite_dg_structure d → MulAut (Order.involution_group d)
  prod : ∀ b, pad_with_N b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  of_target : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : cone_ring_condition K
  lift : ∀ b b', good_element_condition_growth_sequence_moments (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (involution_of_finset P) = involution_of_finset (P.map (π b b').toEmbedding)

def perm_lift_cocycle_axiom : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.involution_group d), (∀ π, good_element_condition_growth_sequence_moments π (lift π)) ∧
  (∀ π π', order_reversing_compatible π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (involution_of_finset P) = involution_of_finset (P.map π.toEmbedding)

def root_continuity_axiom : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (pad_with_N b).Monic ∧ (pad_with_N b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, pad_with_N (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', pad_with_N b' = pad_with_N b → b' = b) ∧ ∀ y : Fin d → ℂ, pad_with_N b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, pad_with_N b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def braid_data_exists : Prop := ∀ d : ℕ, Nonempty (braid_monodromy_data d)

def matrix_data_bundle : Prop := ∀ (d : ℕ) (R : braid_monodromy_data d) (x : ℝ → finite_dg_structure d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → monodromy_around_circle R.K x g → g (involution_of_finset .univ) = involution_of_finset .univ ∧
    g (involution_of_finset {i | (R.y (x 0) i).re < a}) = involution_of_finset {i | (R.y (x 0) i).re < a}

def monodromy_column_factorization : Prop := ∀ (d : ℕ) (R : braid_monodromy_data d) (x : ℝ → finite_dg_structure d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, pad_with_N (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → monodromy_around_circle R.K x g → smooth_bump_function col m g

def puiseux_root_resolution : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (pad_with_N (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), pad_with_N (b (s ^ N)) = ∏ i, (X - C (y s i))

def circular_monodromy_decomposition : Prop := ∀ (d : ℕ) (R : braid_monodromy_data d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → finite_dg_structure d) g,
    (∀ θ, pad_with_N (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → monodromy_around_circle R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.involution_group d)) (l : List (MulAut (Order.involution_group d))), g = l.prod * φ ∧ Monotone col ∧
        smooth_bump_function col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ smooth_bump_function col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def is_wth_power_form (u : integral_data k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def ext_is_good (u : integral_data k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, is_wth_power_form u a t ∧ is_wth_power_form u b t) ∧ ∀ x ∈ Icc a b, is_wth_power_form u x h

def gram_and_fibre_conditions : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : integral_data k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : integral_data k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.local_component_count β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.def_X O) → DifferentiableOn ℂ Y O

def root_bijection_axiom : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : integral_data k d → ℝ) (W : integral_data k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → integral_data k d × ℝ × ℝ → ℂ
  M : integral_data k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, is_wth_power_form u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, is_wth_power_form w.1 w.2 t
  cross : ∀ u a b h j, ext_is_good u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, ext_is_good u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, ext_is_good u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def exists_derivation_unit_value : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def frame_multiplicativity_continuity : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : integral_data k d) (a b h : ℝ), 0 < k → ext_is_good u a b h →
  (∀ c, ext_is_good u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', is_wth_power_form u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, ext_is_good u' a b h ∧ S.M u' a b h = S.M u a b h

def frame_winding_number_local_connectivity : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : integral_data k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t) →
  u.local_component_count β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.def_X (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def frame_periodic_function_existence : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : integral_data k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → ext_is_good u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.def_X {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.def_X univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, is_wth_power_form u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def coherent_pair_property : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × integral_data k d => integral_data.loc_scale w.1 w.2) univ ∧
  ∀ (u : integral_data k d) (κ : ℂ), integral_data.loc_scale 1 u = u ∧ (∀ κ', integral_data.loc_scale (κ' * κ) u = integral_data.loc_scale κ' (integral_data.loc_scale κ u)) ∧
    (∀ y : Fin d → ℂ, pad_with_N u.2 = ∏ i, (X - C (y i)) → pad_with_N (integral_data.loc_scale κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((integral_data.loc_scale κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((integral_data.loc_scale κ u).sub_equiv_mapped_inductive ↔ u.sub_equiv_mapped_inductive) ∧ ((integral_data.loc_scale κ u).good_function_structure_probabilistic_independence_bounds ↔ u.good_function_structure_probabilistic_independence_bounds)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → integral_data k d, integral_data.separation_condition_fiber_polynomial_separation (fun s => integral_data.loc_scale κ (v s)) → integral_data.separation_condition_fiber_polynomial_separation v)

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
