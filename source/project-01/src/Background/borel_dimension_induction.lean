import Mathlib
import Background.closed_immersion_pullback
import Background.scheme_dim_torsion_data

universe u

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure borel_2 where
  torsion_condition : ∀ T : torsion_data.{u},
    (∀ S : torsion_data.{u}, S.dim < T.dim → S.ultrafilter_limit_homomorphism) → ℕ → T.ultrafilter_limit_homomorphism
  borel_condition : ∀ T : torsion_data.{u},
    (∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) → T.ultrafilter_limit_homomorphism
  h_uniform_family : ∀ T : torsion_data.{u},
    (∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) → T.ultrafilter_limit_homomorphism

namespace borel_2

def borel_apply_strict (B : borel_2.{u}) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) :
    uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  fun T => B.torsion_condition T (fun S _ => L S) j

theorem borel_apply_strict_eq (B : borel_2.{u}) (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ)
    (T : torsion_data.{u}) :
    B.borel_apply_strict L j T = B.torsion_condition T (fun S _ => L S) j := rfl

def borel_apply_family (B : borel_2.{u}) (D : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  fun T => B.h_uniform_family T (fun S _ j => D j S)

theorem borel_apply_family_eq (B : borel_2.{u}) (D : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T : torsion_data.{u}) :
    B.borel_apply_family D T = B.h_uniform_family T (fun S _ j => D j S) := rfl

def borel_apply_le (B : borel_2.{u}) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  fun T => B.borel_condition T (fun S _ => A S)

theorem borel_apply_le_eq (B : borel_2.{u}) (A : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (T : torsion_data.{u}) :
    B.borel_apply_le A T = B.borel_condition T (fun S _ => A S) := rfl

def hensel_derivative_val_one_factorization (B : borel_2.{u}) (L : pair_of_uniform_families.{u}) : pair_of_uniform_families.{u} where
  borel_condition := B.borel_apply_le (B.borel_apply_family (fun j => B.borel_apply_strict L.borel_condition j))
  h_uniform_family := B.borel_apply_family (fun j => B.borel_apply_strict L.borel_condition j)

@[simp] theorem borel_step_family_eq (B : borel_2.{u}) (L : pair_of_uniform_families.{u}) :
    (B.hensel_derivative_val_one_factorization L).h_uniform_family = B.borel_apply_family (fun j => B.borel_apply_strict L.borel_condition j) := rfl

@[simp] theorem borel_step_le_eq (B : borel_2.{u}) (L : pair_of_uniform_families.{u}) :
    (B.hensel_derivative_val_one_factorization L).borel_condition =
      B.borel_apply_le (B.borel_apply_family (fun j => B.borel_apply_strict L.borel_condition j)) := rfl

def borel_iterate (B : borel_2.{u}) : ℕ → pair_of_uniform_families.{u}
  | 0 => diagonal_pair.{u}
  | n + 1 => B.hensel_derivative_val_one_factorization (B.borel_iterate n)

def borel_next (B : borel_2.{u}) (n : ℕ) : pair_of_uniform_families.{u} := B.hensel_derivative_val_one_factorization (B.borel_iterate n)

@[simp] theorem borel_iterate_zero (B : borel_2.{u}) :
    B.borel_iterate 0 = diagonal_pair.{u} := rfl

theorem borel_next_eq (B : borel_2.{u}) (n : ℕ) :
    B.borel_next n = B.hensel_derivative_val_one_factorization (B.borel_iterate n) := rfl

@[simp] theorem successor_step (B : borel_2.{u}) (n : ℕ) :
    B.borel_iterate (n + 1) = B.borel_next n := rfl

def stage_map_composition (B : borel_2.{u}) (n : ℕ) (j : ℕ) : uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  B.borel_apply_strict (B.borel_iterate n).borel_condition j

theorem lower_map_factorization (B : borel_2.{u}) (n : ℕ) :
    (B.borel_next n).h_uniform_family = B.borel_apply_family (fun j => B.stage_map_composition n j) := rfl

theorem structure_map_recovery (B : borel_2.{u}) (n : ℕ) :
    (B.borel_next n).borel_condition = B.borel_apply_le (B.borel_next n).h_uniform_family := rfl

structure tower_axioms (B : borel_2.{u}) : Prop where
  uniform_family_axiom : ∀ (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
    tower_induction_hypothesis (fun d => d < n) L O →
    ∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (B.borel_apply_strict L j) L
  tower_axiom : ∀ (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
    tower_induction_hypothesis (fun d => d < n) L O →
    concatenation_compatibility (fun d => d ≤ n) (fun j => B.borel_apply_strict L j)
  h_tower_axiom : ∀ (n : ℕ) (A L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
    full_inductive_property (fun d => d ≤ n) A L →
    tower_induction_hypothesis (fun d => d ≤ n) (B.borel_apply_le A) A
  h_tower_axiom_2 : ∀ (n : ℕ) (D : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u}),
    tower_induction_hypothesis (fun d => d < n) L O →
    (∀ j : ℕ, boundary_step_inductive_hypothesis (fun d => d ≤ n) j (D j) L) →
    concatenation_compatibility (fun d => d ≤ n) D →
    full_inductive_property (fun d => d ≤ n) (B.borel_apply_family D) L

private theorem upper_map_agrees_on_low_dim (B : borel_2.{u}) (L L' : pair_of_uniform_families.{u})
    (T : torsion_data.{u})
    (h : ∀ S : torsion_data.{u}, S.dim < T.dim → L.borel_condition S = L'.borel_condition S) :
    (B.hensel_derivative_val_one_factorization L).h_uniform_family T = (B.hensel_derivative_val_one_factorization L').h_uniform_family T := by
  have h_sum_elim_eq : (fun (S : torsion_data.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.borel_apply_strict L.borel_condition j S)
      = (fun (S : torsion_data.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.borel_apply_strict L'.borel_condition j S) := by
    funext S hS j
    have hinner : (fun (S' : torsion_data.{u}) (_ : S'.dim < S.dim) => L.borel_condition S')
        = (fun (S' : torsion_data.{u}) (_ : S'.dim < S.dim) => L'.borel_condition S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.torsion_condition S (fun S' _ => L.borel_condition S') j
        = B.torsion_condition S (fun S' _ => L'.borel_condition S') j
    exact congrArg (fun f => B.torsion_condition S f j) hinner
  show B.h_uniform_family T (fun S _ j => B.borel_apply_strict L.borel_condition j S)
      = B.h_uniform_family T (fun S _ j => B.borel_apply_strict L'.borel_condition j S)
  exact congrArg (B.h_uniform_family T) h_sum_elim_eq

private theorem structure_map_agrees_on_low_dim (B : borel_2.{u}) (L L' : pair_of_uniform_families.{u})
    (T : torsion_data.{u})
    (h : ∀ S : torsion_data.{u}, S.dim < T.dim → L.borel_condition S = L'.borel_condition S) :
    (B.hensel_derivative_val_one_factorization L).borel_condition T = (B.hensel_derivative_val_one_factorization L').borel_condition T := by
  have h_sum_elim_eq : (fun (S : torsion_data.{u}) (_ : S.dim ≤ T.dim) => (B.hensel_derivative_val_one_factorization L).h_uniform_family S)
      = (fun (S : torsion_data.{u}) (_ : S.dim ≤ T.dim) => (B.hensel_derivative_val_one_factorization L').h_uniform_family S) := by
    funext S hS
    exact upper_map_agrees_on_low_dim B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.borel_condition T (fun S _ => (B.hensel_derivative_val_one_factorization L).h_uniform_family S)
      = B.borel_condition T (fun S _ => (B.hensel_derivative_val_one_factorization L').h_uniform_family S)
  exact congrArg (B.borel_condition T) h_sum_elim_eq

private theorem stabilization_beyond_dimension (B : borel_2.{u}) :
    ∀ (d : ℕ) (T : torsion_data.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.borel_iterate m).borel_condition T = (B.borel_iterate M).borel_condition T ∧
        (B.borel_iterate m).h_uniform_family T = (B.borel_iterate M).h_uniform_family T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : torsion_data.{u}, S.dim < T.dim →
          (B.borel_iterate m').borel_condition S = (B.borel_iterate M').borel_condition S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨structure_map_agrees_on_low_dim B (B.borel_iterate m') (B.borel_iterate M') T h0,
        upper_map_agrees_on_low_dim B (B.borel_iterate m') (B.borel_iterate M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : torsion_data.{u}, S.dim < T.dim →
          (B.borel_iterate m').borel_condition S = (B.borel_iterate M').borel_condition S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨structure_map_agrees_on_low_dim B (B.borel_iterate m') (B.borel_iterate M') T h0,
        upper_map_agrees_on_low_dim B (B.borel_iterate m') (B.borel_iterate M') T h0⟩

private theorem lower_map_is_retraction (B : borel_2.{u}) (hB : B.tower_axioms)
    (n : ℕ) :
    tower_induction_hypothesis (fun d => d < n) (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family := by
  induction n with
  | zero => exact tower_induction_hypothesis_trivial _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have add_order_eq_n_2 : full_inductive_property (fun d => d ≤ n) (B.borel_next n).h_uniform_family
          (B.borel_iterate n).borel_condition :=
        hB.h_tower_axiom_2 n (fun j => B.borel_apply_strict (B.borel_iterate n).borel_condition j)
          (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family ih
          (fun j => hB.uniform_family_axiom n (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family ih j)
          (hB.tower_axiom n (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family ih)
      have hmax : tower_induction_hypothesis (fun d => d ≤ n) (B.borel_next n).borel_condition
          (B.borel_next n).h_uniform_family :=
        hB.h_tower_axiom n (B.borel_next n).h_uniform_family (B.borel_iterate n).borel_condition add_order_eq_n_2
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem lower_map_target_is_retraction (B : borel_2.{u}) (hB : B.tower_axioms) (n : ℕ) :
    full_inductive_property (fun d => d ≤ n) (B.borel_next n).h_uniform_family (B.borel_iterate n).borel_condition :=
  hB.h_tower_axiom_2 n (fun j => B.borel_apply_strict (B.borel_iterate n).borel_condition j)
    (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family
    (lower_map_is_retraction B hB n)
    (fun j => hB.uniform_family_axiom n (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family
      (lower_map_is_retraction B hB n) j)
    (hB.tower_axiom n (B.borel_iterate n).borel_condition (B.borel_iterate n).h_uniform_family
      (lower_map_is_retraction B hB n))

theorem lower_map_retraction_pair (B : borel_2.{u}) (hB : B.tower_axioms) (n : ℕ) :
    tower_induction_hypothesis (fun d => d ≤ n) (B.borel_next n).borel_condition (B.borel_next n).h_uniform_family :=
  hB.h_tower_axiom n (B.borel_next n).h_uniform_family (B.borel_iterate n).borel_condition
    (lower_map_target_is_retraction B hB n)

theorem lower_map_structure_stabilizes (B : borel_2.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : torsion_data.{u}) (hT : T.dim ≤ n) :
    (B.borel_next N).borel_condition T = (B.borel_next n).borel_condition T :=
  (stabilization_beyond_dimension B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem lower_map_structure_at_dim (B : borel_2.{u}) (T : torsion_data.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.borel_next N).borel_condition T = (B.borel_next T.dim).borel_condition T :=
  lower_map_structure_stabilizes B hT T le_rfl

theorem lower_map_upper_stabilizes (B : borel_2.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : torsion_data.{u}) (hT : T.dim ≤ n) :
    (B.borel_next N).h_uniform_family T = (B.borel_next n).h_uniform_family T :=
  (stabilization_beyond_dimension B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem lower_map_upper_at_dim (B : borel_2.{u}) (T : torsion_data.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.borel_next N).h_uniform_family T = (B.borel_next T.dim).h_uniform_family T :=
  lower_map_upper_stabilizes B hT T le_rfl

end borel_2

end ideal_sheaf_smooth_resolution
