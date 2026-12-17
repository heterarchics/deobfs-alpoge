import Proofs.span_submodule_heights
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.twisted_matrix_ring_equiv
open Module Matrix

variable {ι T : Type}

theorem eval_mul_ring_equiv_distributes (s : Q ≃+* Q) (e : ℕ) (u u' : ι → Q) :
    product_powers e (to_function u (s ∘ u')) = fun W => product_powers e u (Prod.fst ∘ W) * s (product_powers e u' (Prod.snd ∘ W)) := by
  funext W
  simp only [product_powers, to_function, Function.comp_apply, map_prod, Finset.prod_mul_distrib]

theorem eval_twisted_pair_decomposition (x : T → ι → Q) (s : Q ≃+* Q) (e : ℕ) (p : T × T) :
    product_powers e (off_diag_param x s p) = fun W => product_powers e (x p.1) (Prod.fst ∘ W) * s (product_powers e (x p.2) (Prod.snd ∘ W)) :=
  eval_mul_ring_equiv_distributes s e (x p.1) (x p.2)

def truncated_expansion (ι : Type) : ((Fin 2 → ι) × (Fin 2 → ι)) × ((Fin 2 → ι) × (Fin 2 → ι)) ≃
    (Fin 2 → ι × ι) × (Fin 2 → ι × ι) where
  toFun v := (fun i => (v.1.1 i, v.2.1 i), fun i => (v.1.2 i, v.2.2 i))
  invFun W := ((Prod.fst ∘ W.1, Prod.fst ∘ W.2), (Prod.snd ∘ W.1, Prod.snd ∘ W.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_algebra_map_by_predicate [Fintype ι] (s : Q ≃+* Q) (F G : (Fin 2 → ι) × (Fin 2 → ι) → Q) :
    (∑ V, F V) * s (∑ V, G V) = ∑ W : (Fin 2 → ι × ι) × (Fin 2 → ι × ι),
      F (Prod.fst ∘ W.1, Prod.fst ∘ W.2) * s (G (Prod.snd ∘ W.1, Prod.snd ∘ W.2)) := by
  rw [map_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (truncated_expansion ι) _ _ (fun _ => rfl)

def adjoined_subalgebra [Fintype ι] (L : arithmetic_geometry_heights ι) (s : Q ≃+* Q) : arithmetic_geometry_heights (ι × ι) :=
  Matrix.of fun k W => L (k.1.1, k.2.1) (Prod.fst ∘ W.1, Prod.fst ∘ W.2) *
    s (L (k.1.2, k.2.2) (Prod.snd ∘ W.1, Prod.snd ∘ W.2))

theorem twisted_matrix_entry_decomposition [Fintype ι] (L : arithmetic_geometry_heights ι) (s : Q ≃+* Q) (u u' w w' : ι → Q) (k : (ι × ι) × (ι × ι)) :
    ad_equiv_t_scalar_action (adjoined_subalgebra L s) (to_function u (s ∘ u')) (to_function w (s ∘ w')) k =
      ad_equiv_t_scalar_action L u w (k.1.1, k.2.1) * s (ad_equiv_t_scalar_action L u' w' (k.1.2, k.2.2)) := by
  simp only [ad_equiv_t_scalar_action, eval_mul_ring_equiv_distributes]
  simp only [Matrix.mulVec, dotProduct, adjoined_subalgebra, Matrix.of_apply, to_function]
  rw [split_algebra_map_by_predicate]
  refine Fintype.sum_congr _ _ (fun W => ?_)
  simp only [map_mul]
  ring

theorem twisted_preserves_opaque_property [Fintype ι] [AddCommGroup T] (x : T → ι → Q) (L : arithmetic_geometry_heights ι) (s : Q ≃+* Q)
    (h : additive_characteroid_structure x L) : additive_characteroid_structure (off_diag_param x s) (adjoined_subalgebra L s) where
  ne p := by
    intro h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (h.ne p.2)
    have h1 := congrFun h0 (i, j)
    simp only [off_diag_param, to_function, Function.comp_apply, Pi.zero_apply] at h1 hi hj
    exact mul_ne_zero hi ((map_ne_zero s).2 hj) h1
  add p q := by
    obtain ⟨c₁, hc₁, e₁⟩ := h.add p.1 q.1
    obtain ⟨c₂, hc₂, e₂⟩ := h.add p.2 q.2
    refine ⟨c₁ * s c₂, mul_ne_zero hc₁ ((map_ne_zero s).2 hc₂), ?_⟩
    funext k
    simp only [off_diag_param]
    rw [twisted_matrix_entry_decomposition, e₁, e₂]
    simp only [Pi.smul_apply, smul_eq_mul, to_function, Function.comp_apply, Prod.fst_add, Prod.snd_add,
      Prod.fst_sub, Prod.snd_sub, map_mul]
    ring

def prod_type_decidable (s : Q ≃+* Q) (f g : T → Q) : T × T → Q := fun z => f z.1 * s (g z.2)

theorem twisted_product_in_span (s : Q ≃+* Q) (A : Set (T → Q)) {f g : T → Q}
    (hf : f ∈ Submodule.span Q A) (hg : g ∈ Submodule.span Q A) :
    prod_type_decidable s f g ∈ Submodule.span Q (Set.image2 (prod_type_decidable s) A A) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    induction hg using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span ⟨f, hf, g, hg, rfl⟩
    | zero =>
      have e : prod_type_decidable s f (0 : T → Q) = 0 := by
        funext z; simp only [prod_type_decidable, Pi.zero_apply, map_zero, mul_zero]
      rw [e]; exact Submodule.zero_mem _
    | add g₁ g₂ _ _ h₁ h₂ =>
      have e : prod_type_decidable s f (g₁ + g₂) = prod_type_decidable s f g₁ + prod_type_decidable s f g₂ := by
        funext z; simp only [prod_type_decidable, Pi.add_apply, map_add]; ring
      rw [e]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ h =>
      have e : prod_type_decidable s f (c • g) = s c • prod_type_decidable s f g := by
        funext z; simp only [prod_type_decidable, Pi.smul_apply, smul_eq_mul, map_mul]; ring
      rw [e]; exact Submodule.smul_mem _ _ h
  | zero =>
    have e : prod_type_decidable s (0 : T → Q) g = 0 := by
      funext z; simp only [prod_type_decidable, Pi.zero_apply, zero_mul]
    rw [e]; exact Submodule.zero_mem _
  | add f₁ f₂ _ _ h₁ h₂ =>
    have e : prod_type_decidable s (f₁ + f₂) g = prod_type_decidable s f₁ g + prod_type_decidable s f₂ g := by
      funext z; simp only [prod_type_decidable, Pi.add_apply]; ring
    rw [e]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ h =>
    have e : prod_type_decidable s (c • f) g = c • prod_type_decidable s f g := by
      funext z; simp only [prod_type_decidable, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ h

theorem span_equality_preserved_under_twist (s : Q ≃+* Q) {A B : Set (T → Q)} (h : Submodule.span Q A = Submodule.span Q B) :
    Submodule.span Q (Set.image2 (prod_type_decidable s) A A) = Submodule.span Q (Set.image2 (prod_type_decidable s) B B) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨f, hf, g, hg, rfl⟩
  · exact twisted_product_in_span s B (by rw [← h]; exact Submodule.subset_span hf) (by rw [← h]; exact Submodule.subset_span hg)
  · exact twisted_product_in_span s A (by rw [h]; exact Submodule.subset_span hf) (by rw [h]; exact Submodule.subset_span hg)

theorem range_image2_factorization {I K α γ : Type} (gy : I → γ) (nested_aeval_evaluation_map : K → α) (F : α → α → γ) (p q : I → K)
    (h : ∀ J, gy J = F (nested_aeval_evaluation_map (p J)) (nested_aeval_evaluation_map (q J))) (hs : ∀ k₁ k₂, ∃ J, p J = k₁ ∧ q J = k₂) :
    Set.range gy = Set.image2 F (Set.range nested_aeval_evaluation_map) (Set.range nested_aeval_evaluation_map) := by
  ext y; constructor
  · rintro ⟨J, rfl⟩; exact ⟨_, ⟨p J, rfl⟩, _, ⟨q J, rfl⟩, (h J).symm⟩
  · rintro ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    obtain ⟨J, h₁, h₂⟩ := hs k₁ k₂
    exact ⟨J, by rw [h, h₁, h₂]⟩

theorem twisted_preserves_opaque_bound [AddCommGroup T] (x : T → ι → Q) (s : Q ≃+* Q) (C : ℕ) (h : rank_approximation_property x C) :
    rank_approximation_property (off_diag_param x s) C := by
  intro ν a b hb
  obtain ⟨c, hc, h_deformation⟩ := h ν a b hb
  refine ⟨fun z => c z.1 * s (c z.2), fun z => mul_ne_zero (hc _) ((map_ne_zero s).2 (hc _)), ?_⟩
  have e1 : Set.range (fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (off_diag_param x s) (2 ^ ν) a b z J) =
      Set.image2 (prod_type_decidable s) (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J)
        (Set.range fun (J : (Fin a → ι) × (Fin b → ι)) (z : T) => c z * row x (2 ^ ν) a b z J) := by
    refine range_image2_factorization _ _ _ (fun J => (Prod.fst ∘ J.1, Prod.fst ∘ J.2)) (fun J => (Prod.snd ∘ J.1, Prod.snd ∘ J.2))
      (fun J => ?_) (fun k₁ k₂ => ⟨(fun i => (k₁.1 i, k₂.1 i), fun i => (k₁.2 i, k₂.2 i)), rfl, rfl⟩)
    funext z
    simp only [prod_type_decidable, row, eval_twisted_pair_decomposition]
    simp only [to_function, Prod.smul_fst, Prod.smul_snd, map_mul]
    ring
  have e2 : Set.range (fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) => product_powers (a * 4 ^ ν + b) (off_diag_param x s z) w) =
      Set.image2 (prod_type_decidable s) (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => product_powers (a * 4 ^ ν + b) (x z) w)
        (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι) (z : T) => product_powers (a * 4 ^ ν + b) (x z) w) := by
    refine range_image2_factorization _ _ _ (fun w => Prod.fst ∘ w) (fun w => Prod.snd ∘ w)
      (fun w => ?_) (fun k₁ k₂ => ⟨fun i => (k₁ i, k₂ i), rfl, rfl⟩)
    funext z
    simp only [prod_type_decidable, eval_twisted_pair_decomposition]
  show Submodule.span Q (Set.range fun (J : (Fin a → ι × ι) × (Fin b → ι × ι)) (z : T × T) =>
        c z.1 * s (c z.2) * row (off_diag_param x s) (2 ^ ν) a b z J) =
      Submodule.span Q (Set.range fun (w : Fin (a * 4 ^ ν + b) → ι × ι) (z : T × T) =>
        product_powers (a * 4 ^ ν + b) (off_diag_param x s z) w)
  rw [e1, e2]
  exact span_equality_preserved_under_twist s h_deformation

end theta_abelian_variety_heights.P.twisted_matrix_ring_equiv

theorem theta_abelian_variety_heights.P.to_function : theta_abelian_variety_heights.main_height_theorem_statement := by
  intro ι T _ _ x L s hc
  exact ⟨⟨_, theta_abelian_variety_heights.P.twisted_matrix_ring_equiv.twisted_preserves_opaque_property x L s hc⟩, fun C h => theta_abelian_variety_heights.P.twisted_matrix_ring_equiv.twisted_preserves_opaque_bound x s C h⟩
