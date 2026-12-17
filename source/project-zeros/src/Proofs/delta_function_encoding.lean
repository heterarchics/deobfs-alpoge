module

public import Proofs.weighted_family_properties

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {A B ι κ : Type}

structure delta_function_structure (e : weighted_family A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : weighted_family B) (φ : B → A) : weighted_family A := { e with T := Function.extend φ e.T 0 }

open Classical in
private def product_encoding_pair (e : weighted_family B) (e' : weighted_family A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    pairing_structure ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset euclidean_plane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem push_preserves_relation_delta_kernel_encoding {e : weighted_family B} {e' : weighted_family A} {φ : B → A} (hφ : Function.Injective φ)
    {ψ : B → ∀ l, e.X l} (he : delta_function_structure e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0)
    (house_one_le_one_house_function_and_theta_polynomials : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (generic_point_eq : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) →
      ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (almost_every : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.kronecker_delta_index ≤ e'.kronecker_delta_index) : (push e φ).structure_dominance_transitive_closure e' := by
  classical
  have key : ∀ α x x', (∏ z, (product_encoding_pair e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 →
      ∃ β, α = φ β ∧ x' = ψ' β := by
    intro α x x' h
    obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul h)
      ⟨0, mem_insert_self _ _⟩ (mem_univ _))).1
    exact generic_point_eq α x' β₀ (right_ne_zero_of_mul h) hβ₀
  refine .single ⟨hd, product_encoding_pair e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => not_not.1 fun h =>
        hx' (by obtain ⟨β', h1, rfl⟩ := key _ x x' h; rw [hφ h1]), house_one_le_one_house_function_and_theta_polynomials, mul_one]
      simp only [push, hφ.extend_apply]
      by_cases hx : x = ψ β
      · subst hx
        rw [he.one]
        refine (prod_eq_one fun _ _ => ?_).symm
        exact if_pos ⟨β, fun _ _ => rfl, fun _ _ => rfl⟩
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        rw [he.zero β x hx]
        refine (prod_eq_zero (mem_univ ((product_encoding_pair e e' ψ ψ').p l)) ?_).symm
        simp only [product_encoding_pair]
        refine if_neg ?_
        rintro ⟨β', h1, h2⟩
        exact hl ((h1 l rfl).trans (almost_every l β β' h2).symm)
    · rw [show (push e φ).T α x = 0 from congrFun (Function.extend_apply' _ _ _ hα) x]
      exact (sum_eq_zero fun x' _ => not_not.1 fun h =>
        hα ((key α x x' h).imp fun _ h1 => h1.1.symm)).symm
  · simpa [weighted_family.step_integral, push, hwt, sum_eq_zero fun l _ => he.wt l (x l)] using hw

theorem delta_function_structure.nonzero_implies_psi {e : weighted_family A} {ψ} (h : delta_function_structure e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  not_not.1 fun kernel_nonzero_2 => hx (h.zero ω x kernel_nonzero_2)

theorem relation_from_weight_and_data {e e' : weighted_family A} {ψ ψ'} (he : delta_function_structure e ψ) (coroot_commutes_with_other_e : delta_function_structure e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (almost_every : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.kronecker_delta_index ≤ e'.kronecker_delta_index) : e.structure_dominance_transitive_closure e' := by
  have := push_preserves_relation_delta_kernel_encoding Function.injective_id he ψ' coroot_commutes_with_other_e.wt coroot_commutes_with_other_e.one
    (fun α _ _ hx _ => ⟨α, rfl, coroot_commutes_with_other_e.nonzero_implies_psi hx⟩) hd almost_every hw
  rwa [push, Function.extend_id] at this

namespace delta_function_structure
variable {e : weighted_family A} {ψ : A → ∀ l, e.X l} {e' : weighted_family B} {ψ' : B → ∀ l, e'.X l}

theorem pair_bounded (A : Type) [Fintype A] : delta_function_structure (weighted_family.pair_bounded A) fun ω _ => ω :=
  ⟨fun _ => if_pos rfl, fun _ x hx => if_neg fun h => hx (funext fun _ => h), fun _ _ => rfl⟩

theorem up (h : delta_function_structure e ψ) (c : ℝ) : delta_function_structure (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem rmk_dual (h : delta_function_structure e ψ) : delta_function_structure e.rmk_dual ψ := ⟨h.one, h.zero, h.wt⟩
theorem scaling (h : delta_function_structure e ψ) (t : ℝ) : delta_function_structure (e.scaling t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem preimage_2 (h : delta_function_structure e ψ) (f : B → A) : delta_function_structure (e.preimage_2 f) fun β => ψ (f β) :=
  ⟨fun β => h.one (f β), fun β => h.zero (f β), h.wt⟩

theorem mul (h : delta_function_structure e ψ) (h' : delta_function_structure e' ψ') :
    delta_function_structure (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := not_not.1 fun h0 => hx <| funext fun
    | .inl l => congrFun (h.nonzero_implies_psi (left_ne_zero_of_mul h0)) l
    | .inr l => congrFun (h'.nonzero_implies_psi (right_ne_zero_of_mul h0)) l
  wt
    | .inl l, x => h.wt l x
    | .inr l, x => h'.wt l x

theorem iInf_mem_x {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, weighted_family (A p)}
    {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, delta_function_structure (e p) (ψ p)) : delta_function_structure (weighted_family.iInf_mem_x e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one (ω p)
  zero ω x hx := by
    obtain ⟨⟨p, l⟩, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ p) ((h p).zero (ω p) _ fun hq => hl (congrFun hq l))
  wt l := (h l.1).wt l.2

end delta_function_structure

private theorem push_T_injective_embedding (a : ι → weighted_family B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ)
    (i : ι) (β : B) :
    (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun i => push (a i) φ).T (i, φ β) = (weighted_family.block_diagonal_matrix_house_bound_infrastructure a).T (i, β) := by
  funext z
  simp only [weighted_family.block_diagonal_matrix_house_bound_infrastructure, push, hφ.extend_apply]

private theorem push_T_vanishes_outside_range_delta_kernel_encoding_3 (a : ι → weighted_family B) [Fintype ι] {φ : B → A} {p : ι × A}
    (hp : p ∉ Set.range (Prod.map id φ)) (z) : (weighted_family.block_diagonal_matrix_house_bound_infrastructure fun i => push (a i) φ).T p z = 0 := by
  obtain ⟨i, α⟩ := p
  simp [weighted_family.block_diagonal_matrix_house_bound_infrastructure, push, Function.extend_apply' (f := φ) _ _ α fun ⟨β, h⟩ => hp ⟨(i, β), by simp [h]⟩,
    flat_instance_indexed_norm_entropy_fiber.marginalize_to_index]

theorem ex_scaling_under_injective_embedding_delta_kernel_encoding_3 [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → weighted_family B) (a : ι → weighted_family B) (m : Matrix κ ι ℚ) :
    (onepoint_action s b a m).ex F G =
      Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (onepoint_action s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  set P' := onepoint_action s (fun k => push (b k) φ) (fun i => push (a i) φ) m
  have hT : P'.T = (onepoint_action s b a m).T := by
    funext z
    simp only [P', onepoint_action, flat_instance_indexed_norm_entropy_fiber.up, link_exists_lift]
    refine (Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => sum_eq_zero fun _ _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (push_T_vanishes_outside_range_delta_kernel_encoding_3 b h _)) _) fun ⟨k, β⟩ => ?_).symm
    refine Fintype.sum_of_injective _ (Function.injective_id.prodMap hφ) _ _
      (fun _ h => mul_eq_zero_of_right _ (push_T_vanishes_outside_range_delta_kernel_encoding_3 a h _)) fun ⟨i, α⟩ => ?_
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (by split_ifs <;> simp_all [hφ.eq_iff])
      (congrFun (push_T_injective_embedding b hφ k β) _).symm) (congrFun (push_T_injective_embedding a hφ i α) _).symm
  have h : P' = ((onepoint_action s b a m).flat_set_T P'.T).up
      (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [P', onepoint_action, flat_instance_indexed_norm_entropy_fiber.up, flat_instance_indexed_norm_entropy_fiber.flat_set_T, link_exists_lift, weighted_family.block_diagonal_matrix_house_bound_infrastructure, push]
    congr 1
    ring
  rw [h, hT, flat_instance_indexed_norm_entropy_fiber.ex_upper_equals_lift, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
    one_mul]
  rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
