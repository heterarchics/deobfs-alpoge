import Proofs.order_weight_cocycle_props

namespace bounded_height_framework.height_bound_conjectures_2.Order

open Equiv

variable {d : ℕ}

private lemma gen_is_involutive (i : Fin d) : gen i * gen i = 1 := by
  show PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]
  exact PresentedGroup.one_of_mem ⟨i, rfl⟩

private lemma generator_left_cancellation (i : Fin d) (g : complex_structure_derivation_valuation_complex d) : gen i * (gen i * g) = g := by
  rw [← mul_assoc, gen_is_involutive, one_mul]

private lemma gen_is_self_inverse (i : Fin d) : (gen i)⁻¹ = gen i :=
  inv_eq_of_mul_eq_one_right (gen_is_involutive i)

private lemma word_prod_nil : product_eval ([] : List (Fin d)) = 1 := rfl

private lemma list_prod_cons (x : Fin d) (l : List (Fin d)) : product_eval (x :: l) = gen x * product_eval l := by
  simp [product_eval]

private lemma mul_append (l l' : List (Fin d)) : product_eval (l ++ l') = product_eval l * product_eval l' := by
  simp [product_eval]

private def involution_hom (f : Fin d → complex_structure_derivation_valuation_complex d) (hf : ∀ i, f i * f i = 1) : complex_structure_derivation_valuation_complex d →* complex_structure_derivation_valuation_complex d :=
  PresentedGroup.toGroup (f := f) (by rintro _ ⟨i, rfl⟩; simpa using hf i)

private lemma involution_hom_gen (f : Fin d → complex_structure_derivation_valuation_complex d) (hf : ∀ i, f i * f i = 1) (i : Fin d) :
    involution_hom f hf (gen i) = f i :=
  PresentedGroup.toGroup.of _

private lemma hom_ext_gen {φ ψ : complex_structure_derivation_valuation_complex d →* complex_structure_derivation_valuation_complex d} (h : ∀ i, φ (gen i) = ψ (gen i)) : φ = ψ :=
  PresentedGroup.ext h

private lemma mul_aut_fixes_word_prod (φ : MulAut (complex_structure_derivation_valuation_complex d)) (l : List (Fin d)) (h : ∀ x ∈ l, φ (gen x) = gen x) :
    φ (product_eval l) = product_eval l := by
  induction l with
  | nil => simp [word_prod_nil]
  | cons x l ih =>
    rw [list_prod_cons, map_mul, h x (by simp), ih fun y hy => h y (by simp [hy])]

private lemma fin_range_split_adjacent {a b : Fin d} (hab : (b : ℕ) = a + 1) :
    ∃ l₁ l₂ : List (Fin d), List.finRange d = l₁ ++ a :: b :: l₂ ∧ (∀ x ∈ l₁, x < a) ∧
      ∀ y ∈ l₂, b < y := by
  have hb := b.isLt
  obtain ⟨l₁, l₂, e⟩ : ∃ l₁ l₂, List.finRange d = l₁ ++ a :: b :: l₂ := by
    have e := (List.take_append_drop a (List.finRange d)).symm
    rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega),
      List.drop_eq_getElem_cons (by simp only [List.length_finRange]; omega)] at e
    have h₁ : (List.finRange d)[(a : ℕ)]'(by simp only [List.length_finRange]; omega) = a :=
      Fin.ext (by simp)
    have h₂ : (List.finRange d)[(a : ℕ) + 1]'(by simp only [List.length_finRange]; omega) = b :=
      Fin.ext (by simp [hab])
    simp only [h₁, h₂] at e
    exact ⟨_, _, e⟩
  have hp := List.pairwise_lt_finRange d
  rw [e] at hp
  simp only [List.pairwise_append, List.pairwise_cons] at hp
  exact ⟨l₁, l₂, e, fun x hx => hp.2.2 x hx a (by simp), fun y hy => hp.2.1.2.1 y hy⟩

private def conjugate_gen (a b i : Fin d) : complex_structure_derivation_valuation_complex d :=
  if i = a then gen b else if i = b then gen b * gen a * gen b else gen i

private def inverse_conjugate_gen (a b i : Fin d) : complex_structure_derivation_valuation_complex d :=
  if i = a then gen a * gen b * gen a else if i = b then gen a else gen i

private lemma gen_conj_sq_eq_one (x y : Fin d) : gen x * gen y * gen x * (gen x * gen y * gen x) = 1 := by
  simp only [mul_assoc, generator_left_cancellation, gen_is_involutive]

private lemma conjugate_gen_is_involution (a b i : Fin d) :
    conjugate_gen a b i * conjugate_gen a b i = 1 := by
  unfold conjugate_gen; split_ifs <;> simp only [gen_is_involutive, gen_conj_sq_eq_one]

private lemma inverse_conjugate_gen_is_involution (a b i : Fin d) :
    inverse_conjugate_gen a b i * inverse_conjugate_gen a b i = 1 := by
  unfold inverse_conjugate_gen; split_ifs <;> simp only [gen_is_involutive, gen_conj_sq_eq_one]

private lemma adjacent_ne {a b : Fin d} (hab : (b : ℕ) = a + 1) : a ≠ b := fun h => by
  rw [h] at hab; omega

private lemma adjacent_lt {a b : Fin d} (hab : (b : ℕ) = a + 1) : a < b :=
  Fin.lt_def.2 (by omega)

private lemma adjacent_exists_conjugation {a b : Fin d} (hab : (b : ℕ) = a + 1) : ∃ φ, adjacent_transvection a b φ := by
  have kernel_nonzero := adjacent_ne hab
  let f := involution_hom (conjugate_gen a b) (conjugate_gen_is_involution a b)
  let g := involution_hom (inverse_conjugate_gen a b) (inverse_conjugate_gen_is_involution a b)
  have hf : ∀ i, f (gen i) = conjugate_gen a b i := involution_hom_gen _ _
  have hg : ∀ i, g (gen i) = inverse_conjugate_gen a b i := involution_hom_gen _ _
  have hgf : g.comp f = MonoidHom.id _ := hom_ext_gen fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, conjugate_gen]
    split_ifs with h₁ h₂
    · simp [hg, inverse_conjugate_gen, kernel_nonzero.symm, h₁]
    · simp [hg, inverse_conjugate_gen, kernel_nonzero.symm, h₂, mul_assoc, generator_left_cancellation, gen_is_involutive]
    · simp [hg, inverse_conjugate_gen, h₁, h₂]
  have hfg : f.comp g = MonoidHom.id _ := hom_ext_gen fun i => by
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hg, inverse_conjugate_gen]
    split_ifs with h₁ h₂
    · simp [hf, conjugate_gen, kernel_nonzero.symm, h₁, mul_assoc, generator_left_cancellation, gen_is_involutive]
    · simp [hf, conjugate_gen, h₂]
    · simp [hf, conjugate_gen, h₁, h₂]
  refine ⟨f.toMulEquiv g hgf hfg, hab, ?_, ?_, ?_⟩
  · show f (gen a) = _
    simp [hf, conjugate_gen]
  · show f (gen b) = _
    simp [hf, conjugate_gen, kernel_nonzero.symm]
  · intro i h₁ h₂
    show f (gen i) = _
    simp [hf, conjugate_gen, h₁, h₂]

private lemma word_prod_decompose_finset {l₁ l₂ : List (Fin d)} {a b : Fin d}
    (e : List.finRange d = l₁ ++ a :: b :: l₂) (P : Finset (Fin d)) :
    involution_of_finset P = product_eval (l₁.filter (· ∈ P)) *
      ((if a ∈ P then gen a else 1) * ((if b ∈ P then gen b else 1) * product_eval (l₂.filter (· ∈ P)))) := by
  rw [involution_of_finset, e, List.filter_append, mul_append, List.filter_cons, List.filter_cons]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp [ha, hb, list_prod_cons]

private lemma mem_map_swap_embedding_iff {a b x : Fin d} {P : Finset (Fin d)} :
    x ∈ P.map (swap a b).toEmbedding ↔ swap a b x ∈ P := by
  simp [Finset.mem_map_equiv]

private lemma swap_mul_aut_commutes_with_v {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (complex_structure_derivation_valuation_complex d)}
    (hφ : adjacent_transvection a b φ) (P : Finset (Fin d)) (hP : b ∈ P → a ∈ P) :
    φ (involution_of_finset P) = involution_of_finset (P.map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := fin_range_split_adjacent hab
  have hlt := adjacent_lt hab
  have nonzero_condition : ∀ x ∈ l₁, x ≠ a ∧ x ≠ b := fun x hx => ⟨(h₁ x hx).ne, ((h₁ x hx).trans hlt).ne⟩
  have h_psi_ne_zero : ∀ y ∈ l₂, y ≠ a ∧ y ≠ b := fun y hy => ⟨(hlt.trans (h₂ y hy)).ne', (h₂ y hy).ne'⟩
  have fix : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) → ∀ Q : Finset (Fin d),
      φ (product_eval (l.filter (· ∈ Q))) = product_eval (l.filter (· ∈ Q)) := fun l hl Q =>
    mul_aut_fixes_word_prod φ _ fun x hx => hφ.2.2.2 x (hl x (List.mem_of_mem_filter hx)).1
      (hl x (List.mem_of_mem_filter hx)).2
  have T_r_determine_point : ∀ l : List (Fin d), (∀ x ∈ l, x ≠ a ∧ x ≠ b) →
      l.filter (· ∈ P.map (swap a b).toEmbedding) = l.filter (· ∈ P) := fun l hl =>
    List.filter_congr fun x hx => by
      simp [swap_apply_of_ne_of_ne (hl x hx).1 (hl x hx).2]
  rw [word_prod_decompose_finset e, word_prod_decompose_finset e, map_mul, map_mul, map_mul, fix l₁ nonzero_condition,
    fix l₂ h_psi_ne_zero, T_r_determine_point l₁ nonzero_condition, T_r_determine_point l₂ h_psi_ne_zero]
  simp only [mem_map_swap_embedding_iff, swap_apply_left, swap_apply_right]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P
  · simp [ha, hb, hφ.2.1, hφ.2.2.1, mul_assoc, generator_left_cancellation]
  · simp [ha, hb, hφ.2.1]
  · exact absurd (hP hb) ha
  · simp [ha, hb]

private lemma inverse_swap_mul_perm (a b : Fin d) (π : Perm (Fin d)) (q : Fin d) :
    (swap a b * π)⁻¹ q = π⁻¹ (swap a b q) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

private lemma swap_adjacent_order_iff {a b c q : Fin d} (hab : (b : ℕ) = a + 1) (hc : c ≠ b)
    (hq : ¬(c = a ∧ q = a)) : swap a b c < q ↔ c < swap a b q := by
  rw [swap_apply_def, swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, ← Fin.val_inj, not_and] at * <;> omega

private lemma inversion_set_swap_neq {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p ≠ b) :
    ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap_embedding_iff, Perm.mul_apply,
    inverse_swap_mul_perm]
  refine and_congr_left fun hq => swap_adjacent_order_iff hab hp fun h => ?_
  have hpa : p = π⁻¹ a := by rw [← h.1]; simp
  rw [h.2, swap_apply_left, hpa] at hq
  exact lt_asymm hπ hq

private lemma inversion_set_swap_eq {a b : Fin d} (hab : (b : ℕ) = a + 1) {π : Perm (Fin d)}
    (hπ : π⁻¹ a < π⁻¹ b) {p : Fin d} (hp : π p = b) :
    involution_of_finset ({q | (swap a b * π) p < q ∧ (swap a b * π)⁻¹ q < p} : Finset (Fin d)) =
      gen b * involution_of_finset (({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)).map (swap a b).toEmbedding) := by
  obtain ⟨l₁, l₂, e, h₁, h₂⟩ := fin_range_split_adjacent hab
  have hlt := adjacent_lt hab
  have hpb : p = π⁻¹ b := by rw [← hp]; simp
  have hap : π⁻¹ a < p := hpb ▸ hπ
  rw [word_prod_decompose_finset e, word_prod_decompose_finset e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_map_swap_embedding_iff, Perm.mul_apply,
    inverse_swap_mul_perm, hp, swap_apply_left, swap_apply_right, lt_irrefl, false_and, ite_false,
    hlt.not_gt, ← hpb, hap, hlt, and_self, ite_true, one_mul]
  have e₁ : l₁.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => ((h₁ x hx).not_gt (of_decide_eq_true h).1)
  have e₂ : l₁.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) = [] :=
    List.filter_eq_nil_iff.2 fun x hx h => by
      rw [swap_apply_of_ne_of_ne (h₁ x hx).ne ((h₁ x hx).trans hlt).ne] at h
      exact ((h₁ x hx).trans hlt).not_gt (of_decide_eq_true h).1
  have e₃ : l₂.filter (fun x => decide (a < x ∧ π⁻¹ (swap a b x) < p)) =
      l₂.filter (fun x => decide (b < swap a b x ∧ π⁻¹ (swap a b x) < p)) :=
    List.filter_congr fun y hy => by
      rw [swap_apply_of_ne_of_ne (hlt.trans (h₂ y hy)).ne' (h₂ y hy).ne']
      simp [h₂ y hy, hlt.trans (h₂ y hy)]
  rw [e₁, e₂, e₃, word_prod_nil, one_mul, one_mul]

private lemma swap_mul_preserves_condition {a b : Fin d} (hab : (b : ℕ) = a + 1) {φ : MulAut (complex_structure_derivation_valuation_complex d)}
    (hφ : adjacent_transvection a b φ) {π : Perm (Fin d)} {ψ : MulAut (complex_structure_derivation_valuation_complex d)} (hπ : π⁻¹ a < π⁻¹ b)
    (hψ : kohnen_structure π ψ) : kohnen_structure (swap a b * π) (φ * ψ) := by
  intro p
  have hS : b ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) →
      a ∈ ({q | π p < q ∧ π⁻¹ q < p} : Finset (Fin d)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨h₁, h₂⟩
    have h₃ := hπ.trans h₂
    have hpa : π p ≠ a := fun h => by
      rw [← h] at h₃; simp at h₃
    refine ⟨?_, h₃⟩
    have := Fin.val_ne_of_ne hpa
    rw [Fin.lt_def] at h₁ ⊢
    omega
  rw [MulAut.mul_apply, hψ p, map_mul, map_mul, map_inv, swap_mul_aut_commutes_with_v hab hφ _ hS]
  by_cases hp : π p = b
  · rw [inversion_set_swap_eq hab hπ hp, Perm.mul_apply, hp, swap_apply_right, hφ.2.2.1, mul_inv_rev,
      gen_is_self_inverse]
    simp only [mul_assoc]
  · rw [inversion_set_swap_neq hab hπ hp, Perm.mul_apply]
    by_cases ha : π p = a
    · rw [ha, swap_apply_left, hφ.2.1]
    · rw [swap_apply_of_ne_of_ne ha hp, hφ.2.2.2 _ ha hp]

theorem transvection_extension_main_theorem : transvection_extension := fun _ _ _ =>
  ⟨adjacent_exists_conjugation, fun _ hφ => ⟨swap_mul_aut_commutes_with_v hφ.1 hφ, fun _ _ hπ hψ => swap_mul_preserves_condition hφ.1 hφ hπ hψ⟩⟩

end bounded_height_framework.height_bound_conjectures_2.Order
