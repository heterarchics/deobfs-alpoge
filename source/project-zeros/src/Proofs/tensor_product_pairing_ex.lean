module

public import Proofs.weighted_family_properties
public import Proofs.uniform_bound_tagged_limits
public import Proofs.tree_coloring_potential

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
variable {A B A' B' P : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype P]
  (F : Flat) (s G : ℝ)

private theorem tensor_product_T_factorization (t : weighted_family B) (u : weighted_family A) (t' : weighted_family B') (u' : weighted_family A')
    (k : B → A → ℚ) (k' : B' → A' → ℚ)
    (z) : (link_exists_lift s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).T z =
      (∑ β, ∑ α, k β α * t.T β (fun l => z (.inl (.inl l))) * u.T α fun l => z (.inr (.inl l))) *
        ∑ β, ∑ α, k' β α * t'.T β (fun l => z (.inl (.inr l))) *
          u'.T α fun l => z (.inr (.inr l)) := by
  simp only [link_exists_lift, weighted_family.mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem ex_product_multiplicativity (t : weighted_family B) (u : weighted_family A) (t' : weighted_family B') (u' : weighted_family A') (k : B → A → ℚ)
    (k' : B' → A' → ℚ) :
    (link_exists_lift s (t.mul t') (u.mul u') fun β α => k β.1 α.1 * k' β.2 α.2).ex F G =
      (link_exists_lift s t u k).ex F G * (link_exists_lift s t' u' k').ex F G := by
  rw [← flat_instance_indexed_norm_entropy_fiber.mul_ex_multiplicative F]
  refine flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F G ?_ ?_ <;>
    refine flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization (Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr))
      (by rintro ((_ | _) | (_ | _)) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with (_ | _) | (_ | _) <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact tensor_product_T_factorization ..
    | exact Eq.symm (tensor_product_T_factorization s t u t' u' k k' _)
    | (erw [flat_instance_fiber_sigma.mul_eval_add, bifunctor_section_eval, bifunctor_section_eval, bifunctor_section_eval, weighted_family.mul_eval_add, weighted_family.mul_eval_add]
       exact add_add_add_comm ..)

theorem exp_card_product_factorization [Nonempty A] [Nonempty B] :
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) =
    Real.exp (-(s * Real.log (Fintype.card A)) / G) *
      Real.exp (-(s * Real.log (Fintype.card B)) / G) := by
  rw [← Real.exp_add, Fintype.card_prod, Nat.cast_mul, Real.log_mul
    (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  congr 1
  ring

theorem ex_zero_when_is_empty [IsEmpty A] (t u : weighted_family A) : (shifted_pair s t u).ex F G = 0 :=
  flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero F G (funext fun _ => Fintype.sum_empty _)

theorem delta_equals_jacobian (t u : weighted_family A) :
    shifted_pair s t u = (link_exists_lift s t u fun β α => Z_F_family (β = α)).up (-(s * Real.log (Fintype.card A))) := rfl

theorem matrix_transform_evaluation {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → weighted_family A) (a : ι → weighted_family A)
    (m : Matrix κ ι ℚ) :
    onepoint_action s b a m = (link_exists_lift s (weighted_family.block_diagonal_matrix_house_bound_infrastructure b) (weighted_family.block_diagonal_matrix_house_bound_infrastructure a) fun β α => Z_F_family (β.2 = α.2) * m β.1 α.1).up
      (-(s * Real.log (Fintype.card A))) :=
  congrArg (fun k => (link_exists_lift s (weighted_family.block_diagonal_matrix_house_bound_infrastructure b) (weighted_family.block_diagonal_matrix_house_bound_infrastructure a) k).up (-(s * Real.log (Fintype.card A))))
    (funext fun _ => funext fun _ => indicator_mul_rational _)

theorem ex_mul_multiplicativity (t u : weighted_family A) (t' u' : weighted_family B) :
    (shifted_pair s (t.mul t') (u.mul u')).ex F G = (shifted_pair s t u).ex F G * (shifted_pair s t' u').ex F G := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [ex_zero_when_is_empty F s G, ex_zero_when_is_empty F s G t u, zero_mul]
  rcases isEmpty_or_nonempty B with hB | hB
  · rw [ex_zero_when_is_empty F s G, ex_zero_when_is_empty F s G t' u', mul_zero]
  have hk : (fun β α : A × B => Z_F_family (β = α)) = fun β α => Z_F_family (β.1 = α.1) * Z_F_family (β.2 = α.2) :=
    funext fun _ => funext fun _ => (congrArg Z_F_family (propext Prod.ext_iff)).trans (indicator_conjunction_multiplicative _ _)
  rw [delta_equals_jacobian, delta_equals_jacobian, delta_equals_jacobian, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, hk,
    ex_product_multiplicativity F s G t u t' u' (fun β α => Z_F_family (β = α)) fun β α => Z_F_family (β = α), exp_card_product_factorization]
  ring

theorem ex_pi_product_formula (Y : P → flat_instance_indexed_norm_entropy_fiber) : (flat_instance_fiber_sigma.iInf_mem_x Y).ex F G = ∏ p, (Y p).ex F G := by
  by_cases h : ∀ p, (Y p).T ≠ 0
  · rw [flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G (flat_instance_fiber_sigma.sigma_T_nonzero h), flat_instance_fiber_sigma.sigma_sum_x F Y h,
      Finset.sum_div, Real.exp_sum]
    exact prod_congr rfl fun p _ => (flat_instance_indexed_norm_entropy_fiber.ex_eq_exp_when_nonzero F G (h p)).symm
  · push_neg at h
    obtain ⟨p, hp⟩ := h
    rw [flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero F G (funext fun z => prod_eq_zero (mem_univ p) (congrFun hp _)),
      prod_eq_zero (mem_univ p) (flat_instance_indexed_norm_entropy_fiber.ex_vanishes_when_T_zero F G hp)]

variable [DecidableEq P] {𝒜 ℬ : P → Type} [∀ p, Fintype (𝒜 p)] [∀ p, Fintype (ℬ p)]
  (t : ∀ p, weighted_family (ℬ p)) (u : ∀ p, weighted_family (𝒜 p)) (k : ∀ p, ℬ p → 𝒜 p → ℚ)

private theorem pi_T_transform_factorization (z) :
    (link_exists_lift s (weighted_family.iInf_mem_x t) (weighted_family.iInf_mem_x u) fun β α => ∏ p, k p (β p) (α p)).T z =
    ∏ p, ∑ β, ∑ α, k p β α * (t p).T β (fun l => z (.inl ⟨p, l⟩)) *
      (u p).T α fun l => z (.inr ⟨p, l⟩) := by
  simp only [link_exists_lift, weighted_family.iInf_mem_x]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]

private theorem pi_additive (K) (z) : (link_exists_lift s (weighted_family.iInf_mem_x t) (weighted_family.iInf_mem_x u) K).step_integral z =
    ∑ p, ((t p).step_integral (fun l => z (.inl ⟨p, l⟩)) + (u p).step_integral fun l => z (.inr ⟨p, l⟩)) :=
  (bifunctor_section_eval ..).trans <|
    (congrArg₂ (· + ·) (weighted_family.sigma_type_weight_decomposition ..) (weighted_family.sigma_type_weight_decomposition ..)).trans sum_add_distrib.symm

private theorem pi_bilinear_decomposition (z) : (flat_instance_fiber_sigma.iInf_mem_x fun p => link_exists_lift s (t p) (u p) (k p)).step_integral z =
    ∑ p, ((t p).step_integral (fun l => z ⟨p, .inl l⟩) + (u p).step_integral fun l => z ⟨p, .inr l⟩) :=
  (flat_instance_fiber_sigma.sigma_type_weight_decomposition ..).trans (sum_congr rfl fun _ _ => bifunctor_section_eval ..)

theorem ex_product_decomposition : (link_exists_lift s (weighted_family.iInf_mem_x t) (weighted_family.iInf_mem_x u) fun β α => ∏ p, k p (β p) (α p)).ex F G =
    ∏ p, (link_exists_lift s (t p) (u p) (k p)).ex F G := by
  rw [← ex_pi_product_formula]
  refine flat_instance_indexed_norm_entropy_fiber.morphism_preserves_exponent F G
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization (fun v => v.2.map (Sigma.mk v.1) (Sigma.mk v.1) :
        (Σ p, (t p).L ⊕ (u p).L) → (Σ p, (t p).L) ⊕ (Σ p, (u p).L))
      (by rintro ⟨_, _ | _⟩ <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _ | _⟩ <;> exact x) (fun z => ?_) fun z _ => le_of_eq ?_)
    (flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.of_factorization (Sum.elim (fun v => ⟨v.1, .inl v.2⟩) fun v => ⟨v.1, .inr v.2⟩ :
        (Σ p, (t p).L) ⊕ (Σ p, (u p).L) → Σ p, (t p).L ⊕ (u p).L)
      (by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl) (fun _ _ => 1)
      (fun v x => by rcases v with ⟨_, _⟩ | ⟨_, _⟩ <;> exact x) (fun z => ?_)
      fun z _ => le_of_eq ?_)
  all_goals try rw [prod_const_one, one_mul]
  all_goals first
    | exact pi_T_transform_factorization ..
    | exact Eq.symm (pi_T_transform_factorization s t u k _)
    | (simp only [pi_additive, pi_bilinear_decomposition] <;> rfl)

theorem exp_log_card_product (h : ∀ p, Nonempty (𝒜 p)) :
    Real.exp (-(s * Real.log (Fintype.card (∀ p, 𝒜 p))) / G) =
    ∏ p, Real.exp (-(s * Real.log (Fintype.card (𝒜 p))) / G) := by
  rw [Fintype.card_pi, Nat.cast_prod,
    Real.log_prod fun p _ => Nat.cast_ne_zero.2 (@Fintype.card_ne_zero _ _ (h p)),
    ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]

theorem ex_product_decomposition_v2 (t u : ∀ p, weighted_family (𝒜 p)) :
    (shifted_pair s (weighted_family.iInf_mem_x t) (weighted_family.iInf_mem_x u)).ex F G = ∏ p, (shifted_pair s (t p) (u p)).ex F G := by
  by_cases h : ∀ p, Nonempty (𝒜 p)
  · have hk : (fun β α : (∀ p, 𝒜 p) => Z_F_family (β = α)) = fun β α => ∏ p, Z_F_family (β p = α p) :=
      funext fun _ => funext fun _ => (congrArg Z_F_family (propext funext_iff)).trans (indicator_universal_product _)
    rw [delta_equals_jacobian, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, hk, ex_product_decomposition F s G t u fun p β α => Z_F_family (β = α),
      exp_log_card_product s G h, ← prod_mul_distrib]
    refine prod_congr rfl fun p _ => ?_
    rw [delta_equals_jacobian, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift]
  · obtain ⟨p, hp⟩ := not_forall.1 h
    have : IsEmpty (𝒜 p) := not_nonempty_iff.1 hp
    have : IsEmpty (∀ p, 𝒜 p) := isEmpty_pi.2 ⟨p, this⟩
    rw [ex_zero_when_is_empty F s G,
      prod_eq_zero (mem_univ p) (ex_zero_when_is_empty F s G (t p) (u p))]

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
