module
public import Proofs.relation_polynomial_evaluation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
open MvPolynomial functional_relations_and_evaluation_identities

theorem prop_five_term_chain_holds : prop_five_term_chain := by
  intro hC hT hG hM X b s d K 𝒟 ζ x S 𝒯 L _ Γ w hΓ hw hζ hζ' hx
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (fraction_ring_of_mv_poly_algebraic_height_bounds_5 s) K).injective
  have inv : ∀ φ {a c}, 𝒯.tree_eval (false, φ) = a → (a, c) ∈ Γ → w (false, φ) = c ∧ c ≠ 0 ∧ (a⁻¹, c⁻¹) ∈ Γ := by
    rintro φ _ c rfl h
    have h1 : ((𝒯.tree_eval (false, φ))⁻¹, w (true, φ)) ∈ Γ := (hw (true, φ)).2
    have h2 : (𝒯.tree_eval (false, φ) * (𝒯.tree_eval (false, φ))⁻¹, c * w (true, φ)) ∈ Γ := Γ.mul_mem h h1
    rw [mul_inv_cancel₀ (hw _).1] at h2
    have h3 := relation_functionality hΓ h2 Γ.one_mem
    exact ⟨relation_functionality hΓ (hw _).2 h, left_ne_zero_of_mul_eq_one h3, eq_inv_of_mul_eq_one_right h3 ▸ h1⟩
  have smul_zero_is_zero : (ζ, w root_of_unity_index) ∈ Γ := (hw root_of_unity_index).2
  have one_point_to_k : ∀ i, (x i, w (base_variable_index i)) ∈ Γ := fun i => (hw (base_variable_index i)).2
  have scaled_chain_ratio_function := fun i => inv (.inr (.inr (.inr (.inl (i, false))))) rfl (one_point_to_k i)
  have inv_inr_inr_inr_inl := fun i => inv (.inr (.inr (.inr (.inl (i, true))))) (a := 1 - x i) (c := 1 - w (base_variable_index i)) rfl
    (Γ.sub_mem Γ.one_mem (one_point_to_k i))
  have eg : ∀ i j, ∃ c, (𝒟.D j (x i), c) ∈ Γ := fun i j => by
    by_cases h : 𝒟.D j (x i) = 0
    · exact ⟨0, h ▸ Γ.zero_mem⟩
    · have h1 : (nonzero_or_one_algebraic_height_bounds_5 (𝒟.D j (x i)), _) ∈ Γ := (hw (false, .inr (.inr (.inr (.inr (.inl (i, j))))))).2
      rw [nonzero_or_one_algebraic_height_bounds_5, if_neg h] at h1
      exact ⟨_, h1⟩
  choose g hg using eg
  generalize w root_of_unity_index = ζ' at hζ' smul_zero_is_zero ⊢
  generalize hx' : (fun i => w (base_variable_index i)) = x'
  simp only [congrFun hx'] at one_point_to_k scaled_chain_ratio_function inv_inr_inr_inr_inl
  obtain ⟨t1, t2⟩ := hT K L Γ ζ ζ' x x' (fun i j => 𝒟.D j (x i)) g smul_zero_is_zero fun i => ⟨one_point_to_k i, (scaled_chain_ratio_function i).2.2, hg i⟩
  obtain ⟨g1, g2⟩ := hG K 𝒟.D ζ x hζ
  have bs : ∀ c : branch_data d, c.braid_vector ζ' x' g ≠ 0 →
      c.pair_def ζ x ≠ 0 ∧ c.pair_def ζ' x' ≠ 0 ∧ ((c.pair_def ζ x)⁻¹, (c.pair_def ζ' x')⁻¹) ∈ Γ := fun c hc => by
    have h0 : c.pair_def ζ x ≠ 0 := fun h => hc (funext fun j => hΓ _ (by
      have := (t1 c).2.2 j
      rwa [← g1, h, map_zero] at this))
    exact ⟨h0, (inv (.inr (.inr (.inl c))) (if_neg h0) (t1 c).1).2⟩
  obtain ⟨A, hA⟩ := hM L g fun j => by
    obtain ⟨P, hP⟩ := hx j
    refine ⟨fun i => aeval x' (pderiv i P), funext fun l => ?_⟩
    have h1 := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.mul_mem (relation_closed_under_polynomial_evaluation one_point_to_k (pderiv i P)) (hg i l)
    have h2 := hC K _ (𝒟.D l) x P
    rw [hP, 𝒟.coord] at h2
    refine relation_functionality hΓ (a := if l = j then 1 else 0) ?_ ?_
    · rw [h2, Finset.sum_apply]
      rwa [Prod.ext (Prod.fst_sum (s := Finset.univ)) (Prod.snd_sum (s := Finset.univ)) (y := (_, _))] at h1
    · rw [Pi.single_apply]
      split_ifs
      exacts [Γ.one_mem, Γ.zero_mem]
  refine ⟨g, A, ⟨hζ', fun i => ⟨(scaled_chain_ratio_function i).2.1, fun h => (inv_inr_inr_inr_inl i).2.1 (by rw [h, sub_self])⟩, fun c hc => (bs c hc).2.1⟩,
    hA, fun H hH => ?_⟩
  have hb := fun a => bs (H a) fun h => hH (Matrix.det_eq_zero_of_row_eq_zero a fun j => by
    rw [Matrix.of_apply, h, smul_zero, Pi.zero_apply])
  have pj := t2 H fun a => (hb a).2.2
  have ring_int_embedding : matrix_determinant_algebraic_height_bounds_5 ζ x (fun i j => 𝒟.D j (x i)) H ≠ 0 := fun h => hH (hΓ _ (h ▸ pj))
  have v0 : ∀ a, (H a).val ζ x ≠ 0 := fun a => pow_ne_zero _ (hb a).1
  have product_cardinality_term : ∀ a, eval_at_zeta_x ζ x (H a) = (H a).val ζ x := fun a => if_neg (v0 a)
  have p0 : ∏ a, (H a).val ζ x ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => v0 a
  have hom_exists : 𝒟.det (fun a => eval_at_zeta_x ζ x (H a)) =
      (∏ a, (H a).val ζ x) * matrix_determinant_algebraic_height_bounds_5 ζ x (fun i j => 𝒟.D j (x i)) H := by
    simp only [product_cardinality_term]
    exact g2 H fun a => (hb a).1
  obtain ⟨π, hπ⟩ := 𝒯.full H (hom_exists ▸ mul_ne_zero p0 ring_int_embedding)
  refine ⟨⟨_, hπ⟩, π, fun a => (inv (.inr (.inl (H (π a)))) (product_cardinality_term _) (t1 _).2.1).1, ?_⟩
  have h1 : ((∏ i, eval_at_zeta_x ζ x (H (π i))) / 𝒟.det fun i => eval_at_zeta_x ζ x (H (π i)), _) ∈ Γ :=
    (hw (tree_triple_index ⟨_, hπ⟩ 2)).2
  have h2 : (𝒟.det fun i => eval_at_zeta_x ζ x (H (π i))) =
      ((Equiv.Perm.sign π : ℤ) : K) * 𝒟.det fun a => eval_at_zeta_x ζ x (H a) :=
    Matrix.det_permute π (Matrix.of fun a i => 𝒟.D i (eval_at_zeta_x ζ x (H a)))
  rw [h2, hom_exists, Equiv.prod_comp π fun a => eval_at_zeta_x ζ x (H a)] at h1
  simp only [product_cardinality_term] at h1
  refine relation_functionality hΓ (a := 1) ?_ Γ.one_mem
  convert Γ.pow_mem (Γ.mul_mem h1 pj) 2 using 1
  refine Prod.ext ?_ rfl
  show 1 = (_ / _ * _ : K) ^ 2
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> push_cast <;> field_simp

end bounded_height_framework.height_bound_implications.algebraic_height_bounds_4
