import Proofs.padic_matrix_rank
import Proofs.cartan_killing_lie_algebra
import Proofs.cartan_image_integer_matrix
import Proofs.integer_matrix_embedding

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
open Matrix Polynomial almost_complex_lattice_automorphic.L
open Lie (commutator_x is_good_transform)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : data_bundle_almost_complex_lattice_automorphic}

theorem intertwiner_preserves_eigenvector_G {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : ad_cubed_eq_ad G.L y) : ad_cubed_eq_ad D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, ad_cubed_eq_ad] using congrArg (β * ·) ((intertwining_power h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem intertwiner_preserves_inner_product {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : intertwines_ad G.L D.L β) {x y} (c : compatible_data (commutator_x G.L ℂ) x y) : compatible_data (commutator_x D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  real_matrix_conjugation_identity _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.commutator_x _ _).symm) c
theorem submodule_closure_under_adjoint {K : Submodule ℂ (vec_2 D.n ℂ)} (h : ∀ x, ∀ y ∈ K, commutator_x D.L ℂ x y ∈ K) {x y} (c : compatible_data (commutator_x D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem identity_2 {x e f h : vec_2 D.n ℂ} (a : commutator_x D.L ℂ x e = e) (b : commutator_x D.L ℂ x f = -f) (c : commutator_x D.L ℂ x h = 0) (d : commutator_x D.L ℂ e f = h)
    (p : commutator_x D.L ℂ h e = 2 • e) (q : commutator_x D.L ℂ h f = -(2 • f)) : compatible_data (commutator_x D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold commutator_x at * <;> simp only [ad_additive_adjoint_structure_constants, ad_subtractive_simultaneous_diagonalization_lie, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie e x, ad_antisymmetric_simultaneous_diagonalization_lie e h,
      ad_antisymmetric_simultaneous_diagonalization_lie f x, ad_antisymmetric_simultaneous_diagonalization_lie f h, ad_antisymmetric_simultaneous_diagonalization_lie h x, a, b, c, d, p, q] <;> module
theorem three_way_shifted_sum {c : ℂ} {x y : vec_2 D.n ℂ} (a : ad_cubed_eq_ad D.L x) (z : y ≠ 0) (h : commutator_x D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem teichm_ller_lift : main_implication_chain_one_lie_algebra_padic_definitions := fun galois_image_membership _ zmod_multiplication_identity D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := zmod_multiplication_identity r A P.eval_shift_hom.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, left_cancel_J_mul_Jprime, delta_x_expansion_sum, delta_eq_difference, h_main_implication, p1, p2⟩ := polynomial_nat_bounded_by_power P D.mem
  replace delta_x_expansion_sum : ∀ x y, commutator_x D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (delta_x_expansion_sum x y).symm
  have pr : ∀ x y, commutator_x D.L ℂ x (p *ᵥ y) = p *ᵥ commutator_x D.L ℂ x y := fun x y => by rw [commutator_x, commutator_x, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, commutator_x D.L ℂ (p *ᵥ x) y = p *ᵥ commutator_x D.L ℂ x y := fun x y =>
    (ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans ((congrArg _ (pr y x)).trans (by rw [commutator_x, ad_antisymmetric_simultaneous_diagonalization_lie, mulVec_neg, neg_neg, commutator_x]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have span_inclusion : ∀ d, (∀ i, commutator_x D.L ℂ d (P.e i) = 0 ∧ commutator_x D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => ad_trivial_kernel D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.minimal_lie_sub_is_least (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (twisted_discriminant d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.e_i_in_minimal_lie_sub i), ← p2 _ (LT.A.f_i_in_minimal_lie_sub i), pr, pr, ← pl, ← pl, h, commutator_x, commutator_x, ad_zero_simultaneous_diagonalization_lie]; simp⟩
  have he : ∀ (z : H) i, commutator_x D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ commutator_x D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (delta_eq_difference i).1, ← (delta_eq_difference i).2, delta_x_expansion_sum, delta_x_expansion_sum, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (h_main_implication.le ⟨z, rfl⟩)).symm.trans ((span_inclusion _).1 fun i => by simpa [h] using he z i)
  have constant_direction_field : ∀ a : 𝔤, ad_cubed_eq_ad D.L (j a) → j a ≠ 0 → ∃ z : H, compatible_data (commutator_x D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from delta_x_expansion_sum e y, h]; rfl
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := galois_image_membership 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) ackermann3_lower_bound
      (LinearMap.ext fun y => left_cancel_J_mul_Jprime (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← delta_x_expansion_sum, commutator_x])))
    have c : compatible_data (commutator_x D.L ℂ) (j a) (j (⟨_, w_of_WEx_identity⟩ : H)) := by
      dsimp only
      clear w_of_WEx_identity
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => w_of_EE_identity e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (exp_ad_preserves_bracket_equivalence (bracket_equivalence_preserves_nilpotent_trace i g).1 (j e)))
        rw [exp_of_nilpotent_truncated_series (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (w_of_EE_identity e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, w_of_WEx_identity⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (three_way_shifted_sum (bracket_equivalence_preserves_nilpotent_trace c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, y0_in_domain_X, e⟩ := LT.existence_of_weight_vector_from_null_vector b id r
      have := three_way_shifted_sum (bracket_equivalence_preserves_nilpotent_trace c g).1 ((map_ne_zero_iff j left_cancel_J_mul_Jprime).2 y0_in_domain_X) ((delta_x_expansion_sum _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (submodule_closure_under_adjoint (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : commutator_x D.L ℂ (j y) (j (b.h i)) = 0 := (delta_x_expansion_sum _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have q_bracket_bound := (delta_x_expansion_sum _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have pm_identity := (delta_x_expansion_sum _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have ev_negation_identity := (delta_x_expansion_sum _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [delta_eq_difference] at q_bracket_bound pm_identity ev_negation_identity
      change compatible_data _ _ (j (y - _ • b.h i))
      rcases three_way_shifted_sum (bracket_equivalence_preserves_nilpotent_trace c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, identity_2 q.1 q.2 q0 q_bracket_bound pm_identity ev_negation_identity, identity_2 q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((ad_antisymmetric_simultaneous_diagonalization_lie _ _).trans
        (congrArg _ q_bracket_bound)) (by rw [commutator_x, ad_negation_simultaneous_diagonalization_lie, neg_mulVec]; exact neg_eq_iff_eq_neg.2 ev_negation_identity) (by
          rw [commutator_x, ad_negation_simultaneous_diagonalization_lie, neg_mulVec]; exact congrArg _ pm_identity)]
  have one : ∀ x x', ad_cubed_eq_ad D.L x → ad_cubed_eq_ad D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → compatible_data (commutator_x D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, ad_cubed_eq_ad D.L x → ∃ y, j y = p *ᵥ x ∧ ad_cubed_eq_ad D.L (j y) := fun x a => (h_main_implication.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← commutator_x.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using real_matrix_conjugation_identity (B' := commutator_x D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [commutator_x, ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add, mulVec_add, ad_self_zero, ad_antisymmetric_simultaneous_diagonalization_lie (x - _)]
        have k : ∀ c, commutator_x D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, commutator_x, mulVec_zero]
        simp only [← commutator_x.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show compatible_data (commutator_x D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := constant_direction_field y c (e ▸ z), constant_direction_field y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ divisibility_symmetry d'))
  have block_extract_lower_right : ∀ (σ : ℂ ≃+* ℂ) y z, commutator_x D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ commutator_x D.L ℂ y z := fun σ y z => funext fun i => by
    simp [commutator_x, ad, mulVec, dotProduct, Matrix.sum_apply]
  have at_5 : ∀ (σ : ℂ ≃+* ℂ) (y : vec_2 D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : vec_2 D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have trace_zero_sl2_subalgebra : ∀ (σ : ℂ ≃+* ℂ) (y z : vec_2 D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have log2_color_count : ∀ (σ : ℂ ≃+* ℂ) y, ad_cubed_eq_ad D.L y → ad_cubed_eq_ad D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← at_5 σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← commutator_x.eq_1, block_extract_lower_right] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have h_sigma_fixes_ex : ∀ (σ : ℂ ≃+* ℂ) d, definable_by_bounded_degree_polynomials D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← span_inclusion, ← congrArg (definable_by_bounded_degree_polynomials D.L P.e P.f σ) (at_5 σ d)]; simp only [definable_by_bounded_degree_polynomials, block_extract_lower_right, s0]
  obtain ⟨y, c, max_bound_bounded_arithmetic_instances_3_2⟩ := exists_maximalFor_of_wellFoundedGT (compatible_data (commutator_x D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (centralizer_zero P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := real_matrix_conjugation_identity (σ.symm ∘ ·) _ (trace_zero_sl2_subalgebra _) (block_extract_lower_right _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, commutator_x D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, commutator_x, mulVec_zero])
  have c' := real_matrix_conjugation_identity (σ ∘ ·) _ (trace_zero_sl2_subalgebra _) (block_extract_lower_right _) (one _ _ (log2_color_count σ.symm _ (bracket_equivalence_preserves_nilpotent_trace c a).1) (log2_color_count _ _ a') (Iff.trans ⟨submodule_closure_under_adjoint id k,
    submodule_closure_under_adjoint id (divisibility_symmetry k)⟩ ((h_sigma_fixes_ex σ x).symm.trans ((s σ).trans (h_sigma_fixes_ex σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (commutator_x D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ commutator_x D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, commutator_x, commutator_x, ← sub_mulVec, ← ad_subtractive_simultaneous_diagonalization_lie, ← commutator_x.eq_1, ← commutator_x.eq_1, ← block_extract_lower_right, ← trace_zero_sl2_subalgebra σ.symm, mulVec_sub]
    exact congrArg (commutator_x D.L ℂ · _) (funext fun i => by simp; ring)
  refine max_bound_bounded_arithmetic_instances_3_2 (c.trans (at_5 σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← at_5 σ v]
    exact (e _).trans (by rw [block_extract_lower_right, show commutator_x D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.e_i_in_minimal_lie_sub i), sub_self]

end almost_complex_lattice_automorphic.lie_algebra_padic_definitions.K
