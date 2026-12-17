import Proofs.scheme_height_bounds_conjecture
import Proofs.diophantine_approximation_conjecture

noncomputable section

namespace bounded_height_framework.scheme_height_bounds

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures main_approximation_theorem
open scoped Classical

abbrev has_int_sieve_bilinear_intersection_axioms_2 (g J : ℕ) : Type := Fin (dim g 2 + 1) × (Fin (dim g 2) → Fin (J + 1)) × Fin (J + 2)

namespace has_int_sieve_bilinear_intersection_axioms_2

variable {g J : ℕ} (κ : has_int_sieve_bilinear_intersection_axioms_2 g J)

def ν : ℕ := κ.1

def m (j : ℕ) : ℕ := if h : j < dim g 2 then κ.2.1 ⟨j, h⟩ + 1 else 1

def α : ℝ := (κ.2.2 : ℕ) / (J + 1)

def z : ℝ := κ.α ^ 2 * ∑ i ∈ Finset.range κ.ν, (1 / κ.m i : ℝ)

def genus_slope_function : ℝ := (2 * g - 2) * (1 - κ.α) + 3 * κ.z

theorem nu_le_dim : κ.ν ≤ dim g 2 := Nat.le_of_lt_succ κ.1.2

theorem kappa_m_positive_kappa_component_bounds (j : ℕ) : 0 < κ.m j := by unfold m; split_ifs <;> omega

theorem kappa_m_bounded (j : ℕ) : κ.m j ≤ J + 1 := by
  unfold m; split_ifs with h
  exacts [(κ.2.1 ⟨j, h⟩).2, by omega]

theorem kappa_alpha_nonneg : 0 ≤ κ.α := by unfold α; positivity

theorem kappa_alpha_le_one : κ.α ≤ 1 := (div_le_one (by positivity)).2 (by exact_mod_cast Nat.le_of_lt_succ κ.2.2.2)

theorem kappa_z_nonneg : 0 ≤ κ.z := by unfold z; positivity

end has_int_sieve_bilinear_intersection_axioms_2

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r g : ℕ} (b : Fin s → k)
  (n₀ n₁ : ℕ) (G : ∀ w, Fin (dim g w) → K) (q : k)

def exists_kappa_theta_inequality (J : ℕ) (u : Fin r → Fin s → k) (y : ℝ) : Prop := ∃ (κ : has_int_sieve_bilinear_intersection_axioms_2 g J) (θ : ℝ), 0 ≤ θ ∧
  step_case v X b n₀ n₁ G q κ.ν u 0 θ ∧ section_data v X n₀ n₁ G q κ.ν κ.m 0 ∧
    (2 * g - 2) * (max θ (sup_det_log_bound v b u 1 - κ.α * power_ring_hom v q) + sup_det_log_bound v b u r - sup_det_log_bound v b u 1) + 3 * κ.z * power_ring_hom v q ≤ y

structure commutator_square_condition (ν : ℕ) (m : ℕ → ℕ) : Prop where
  wr : ∀ i i' l, represents v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) (fun j => if j < ν then v q ^ m j else 1)
    ((G n₀ i * X.D (G n₀ i') - G n₀ i' * X.D (G n₀ i)) * G n₁ l)
  sq : ∀ (i : Fin (dim g 2)) l, represents v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1))
    (fun j => if ν ≤ i ∧ j < ν then v q else 1) (G 2 i * G (2 * n₀ + n₁ - 1) l)

end

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} (C : integral_data F K n)

def main_height_bound_property_scheme_height_bounds (g n₀ n₁ N₀ J m : ℕ) (X : Frame dual_algebraic_closure_Q K) {s : ℕ} (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) {r : ℕ}
    (u : Fin r → Fin s → dual_algebraic_closure_Q) (ε A : ℝ) : Prop := ∀ f : Fin (dim g m) → K,
  Submodule.span dual_algebraic_closure_Q (.range f) = X.R m 0 → ∃ Z : Finset dual_algebraic_closure_Q, ∀ (E : Type) [Field E] [NumberField E]
  [Algebra E dual_algebraic_closure_Q] (T : Ext E) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) E)
  (q : Fin g → E) (h : ℝ) (y l : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ), (∀ a ∈ Z, is_rational_over E a) →
  (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ weight_set n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (fun j => up (c ν w i j)) ≤ h) →
  ht (fun ν => up (q ν)) ≤ h → (∀ a, ht (u a) ≤ h) →
  (Function.support fun v => y (T.fin v)).Finite → (Function.support fun v => l (T.fin v)).Finite →
  (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim g m) → valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (∀ j, (Q j).upper_tail_sup 0 X.x) →
    Real.exp (l v) * local_weight_scheme_height_bounds v X b m f Q ≤ 1) →
  (∀ v, (2 * g - 2) * sup_det_log_bound (T.inf v) b u r ≤ y (T.inf v)) →
  (∀ v, (2 * g - 2) * sup_det_log_bound (T.fin v) b u r ≤ y (T.fin v) ∨ T.fin v (N₀.factorial : dual_algebraic_closure_Q) = 1 ∧ ∃ ν : Fin g,
    exists_kappa_theta_inequality (T.fin v) X b n₀ n₁ (fun w i => ∑ j, up (c ν w i j) • e w j) (up (q ν)) J u (y (T.fin v))) →
    T.sum_phi l ≤ m * (m - 1) / 2 * T.sum_phi y + finrank ℚ E * (A + ε * h)

def main_existence_statement_scheme_height_bounds : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (C : integral_data F K n), genus_2 dual_algebraic_closure_Q K = g →
    ∃ (X : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      MainHypothesis C g n₀ n₁ N₀ X b e A₀ ∧ diophantine_approximation_main_3 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → dual_algebraic_closure_Q), has_rational_expansion p b u → ∀ ε > 0,
        main_height_bound_property_scheme_height_bounds g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + A J m s n' p ε)

section

variable [NumberField F] (X : Frame dual_algebraic_closure_Q K) (g : ℕ) (l : FinitePlace F) (ν : ℕ)

def good_generators_condition (G : ∀ w, Fin (dim g w) → K) : Prop := ∃ T : Finset (Set K),
  (∀ w ≥ 2, Submodule.span dual_algebraic_closure_Q (.range (G w)) = X.R w 0 ∧ ∀ j, C.is_fixed F (G w j)) ∧
  ∀ v : AbsoluteValue dual_algebraic_closure_Q ℝ, (∀ a : F, v (up a) ≤ 1 ↔ l a ≤ 1) →
    (∀ w ≥ 2, ∀ (a : Fin (dim g w) → dual_algebraic_closure_Q) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, valuation_subring_iff_abs_val_le_one V v ∧
      ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • G w j ∈ V) ∧
    ∀ V, valuation_subring_iff_abs_val_le_one V v → ∃ θ, θ ≠ 0 ∧ element_has_weight_w_form X V 1 θ ∧ (∀ w ≥ 2, ∀ j, G w j / θ ^ w ∈ V) ∧ ({φ ∈ V | C.is_fixed F φ} ∉ T →
      (∀ w ≥ 2, ∀ j, ∃ a, G w j / θ ^ w - algebraMap dual_algebraic_closure_Q K a ∈ V.nonunits) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → element_has_weight_w_form X V.nonunits 2 (G 2 j))

theorem good_generators_iff_exists : special_place_condition C X g l ν ↔ ∃ G, good_generators_condition C X g l ν G := Iff.rfl

def good_generators_with_m_condition (m : ℕ → ℕ) : Prop := ∃ G, good_generators_condition C X g l ν G ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
  ∀ (q : F) (v : AbsoluteValue dual_algebraic_closure_Q ℝ), main_approximation_theorem.weighted_homogeneous_support_condition v l → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
    commutator_square_condition v X n₀ n₁ G (up q) ν m

def integral_approximation_valuation_approximation_2 (J : ℕ) (y : ℝ) : Prop := 2 * g - 2 ≤ y ∨ ∃ κ : has_int_sieve_bilinear_intersection_axioms_2 g J, good_generators_with_m_condition C X g l κ.ν κ.m ∧ κ.genus_slope_function ≤ y

end

def main_theorem_statement_scheme_height_bounds : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
    (C : integral_data F K n), finrank ℚ F ≤ d → genus_2 dual_algebraic_closure_Q K = g → ∃ (Y : Frame dual_algebraic_closure_Q K) (s : ℕ) (b : Fin s → dual_algebraic_closure_Q) (V : ℝ),
      frame_branch_points_bound C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ diophantine_approximation_main_3 Y b g ((N₀ + 1) ^ 2) V ∧ universally_over_number_fields fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          is_rational_over F ≤ is_rational_over E → (∀ l, integral_approximation_valuation_approximation_2 C Y g l J (R l)) →
          LinearIndependent dual_algebraic_closure_Q f → Submodule.span dual_algebraic_closure_Q (.range f) = Y.R m 0 → good_reduction_structure_main_approximation_theorem C Y m f γ γ' →
            atom_2 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * index_shift_fn l) + (2 * g - 2 + ε) * safe_pair_index F) / finrank ℚ F + ε * C.H) + A)

end bounded_height_framework.scheme_height_bounds
