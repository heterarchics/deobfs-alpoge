module
public import Proofs.auxiliary_height_bounds
public import Proofs.mv_polynomial_l1_norm_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

abbrev extended_index_type_schmidt_bunnell_jacobian (ι : Type) (T : Finset ι) (r : ℕ) : Type :=
  {i : ι // i ∉ T} ⊕ (Fin (r + 1) × Fin (r + 1) × Bool)

def embed_index_schmidt_bunnell_jacobian (T : Finset ι) (r : ℕ) (i : ι) : T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r :=
  if h : i ∈ T then .inl ⟨i, h⟩ else .inr (.inl ⟨i, h⟩)

def embed_aux_variable (T : Finset ι) {r : ℕ} (b l : Fin (r + 1)) (β : Bool) : T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r :=
  .inr (.inr (b, l, β))

open Classical in
def build_polynomials (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) {r : ℕ} (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) : extended_index_type_schmidt_bunnell_jacobian ι T r → MvPolynomial (T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r) ℤ
  | .inl i => rename (embed_index_schmidt_bunnell_jacobian T r) (poly_ring i)
  | .inr (b, l, false) => if z b = 0 then X (embed_aux_variable T b l false) else
      X (embed_index_schmidt_bunnell_jacobian T r (witt_index_inr_inr_inr_inl b)) * X (embed_aux_variable T b l false) - X (embed_index_schmidt_bunnell_jacobian T r (witt_index_inr_inr_inr_inl l))
  | .inr (b, l, true) => X (embed_aux_variable T b l true) - 1 - X (embed_aux_variable T b l false)

def eval_extended_assignment (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) : T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r → F
  | .inl t => x t
  | .inr (.inl i) => x i
  | .inr (.inr (b, l, false)) => z l / z b
  | .inr (.inr (b, l, true)) => 1 + z l / z b

def jacobian_matrix_entry_schmidt_bunnell_jacobian (T : Finset ι) {r : ℕ} (v : T → ι → F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (s : T) : T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r → F
  | .inl t => if s = t then 1 else 0
  | .inr (.inl i) => v s i
  | .inr (.inr (b, l, _)) => (v s (witt_index_inr_inr_inr_inl l) - z l / z b * v s (witt_index_inr_inr_inr_inl b)) / z b

omit [Fintype ι] in
private theorem eval_extended_at_inl (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F)
    (i : ι) : eval_extended_assignment T x z (embed_index_schmidt_bunnell_jacobian T r i) = x i := by
  unfold embed_index_schmidt_bunnell_jacobian; split_ifs <;> rfl

omit [Fintype ι] in
private theorem eval_extended_composes_to_x (T : Finset ι) {r : ℕ} (x : ι → F) (z : Fin (r + 1) → F) :
    eval_extended_assignment T x z ∘ embed_index_schmidt_bunnell_jacobian T r = x :=
  funext (eval_extended_at_inl T x z)

omit [Fintype ι] in
private theorem index_embedding_injective_schmidt_bunnell_jacobian (T : Finset ι) (r : ℕ) : Function.Injective (embed_index_schmidt_bunnell_jacobian T r) := by
  intro i j h
  unfold embed_index_schmidt_bunnell_jacobian at h
  split_ifs at h <;> simp_all

omit [Fintype ι] in
private theorem embedding_not_inr_inr (T : Finset ι) (r : ℕ) (i : ι)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) : embed_index_schmidt_bunnell_jacobian T r i ≠ .inr (.inr k) := by
  unfold embed_index_schmidt_bunnell_jacobian; split_ifs <;> simp

omit [Fintype ι] in
private theorem embedding_of_mem_T (T : Finset ι) (r : ℕ) (t : T) : embed_index_schmidt_bunnell_jacobian T r (t : ι) = .inl t := by
  simp [embed_index_schmidt_bunnell_jacobian, t.2]

omit [Fintype ι] in
private theorem embedding_of_not_mem_T (T : Finset ι) (r : ℕ) (i : {i : ι // i ∉ T}) :
    embed_index_schmidt_bunnell_jacobian T r (i : ι) = .inr (.inl i) := by
  simp [embed_index_schmidt_bunnell_jacobian, i.2]

omit [Fintype ι] in
private theorem jacobian_at_embedding_recovers_v (T : Finset ι) {r : ℕ} (v : T → ι → F) (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι)
    (z : Fin (r + 1) → F) (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0) (s : T) (i : ι) :
    jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z s (embed_index_schmidt_bunnell_jacobian T r i) = v s i := by
  unfold embed_index_schmidt_bunnell_jacobian
  split_ifs with h
  · exact (hv1 s ⟨i, h⟩).symm
  · rfl

private theorem pderiv_rename_zero_outside_image {σ τ : Type} (f : σ → τ) (k : τ) (hk : ∀ i, f i ≠ k)
    (p : MvPolynomial σ ℤ) : pderiv k (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p a h => simp [Derivation.leibniz, h, hk a]

private theorem aeval_pderiv_X {σ : Type} [DecidableEq σ] (y : σ → F) (j k : σ) :
    aeval y (pderiv j (X k : MvPolynomial σ ℤ)) = if k = j then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp

omit [Fintype ι] in
private theorem aeval_pderiv_T_variable (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (t : T) :
    aeval (eval_extended_assignment T x z) (pderiv (.inl t) (rename (embed_index_schmidt_bunnell_jacobian T r) P)) =
      aeval x (pderiv (t : ι) P) := by
  rw [← embedding_of_mem_T T r t, pderiv_rename (index_embedding_injective_schmidt_bunnell_jacobian T r), aeval_rename, eval_extended_composes_to_x]

omit [Fintype ι] in
private theorem aeval_pderiv_not_in_T_variable (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (P : MvPolynomial ι ℤ) (k : {i : ι // i ∉ T}) :
    aeval (eval_extended_assignment T x z) (pderiv (.inr (.inl k)) (rename (embed_index_schmidt_bunnell_jacobian T r) P)) =
      aeval x (pderiv (k : ι) P) := by
  rw [← embedding_of_not_mem_T T r k, pderiv_rename (index_embedding_injective_schmidt_bunnell_jacobian T r), aeval_rename,
    eval_extended_composes_to_x]

omit [Fintype ι] in
private theorem pderiv_rename_aux_variable_zero (T : Finset ι) {r : ℕ} (P : MvPolynomial ι ℤ)
    (k : Fin (r + 1) × Fin (r + 1) × Bool) :
    pderiv (.inr (.inr k)) (rename (embed_index_schmidt_bunnell_jacobian T r) P) = 0 :=
  pderiv_rename_zero_outside_image _ _ (fun i => embedding_not_inr_inr T r i k) P

theorem main_jacobian_condition (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : jacobian_nondegeneracy_algebraic_independence_bounding T poly_ring x) {r : ℕ} (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (hxc : ∀ l, x (witt_index_inr_inr_inr_inl l) = z l) (v : T → ι → F)
    (hv1 : ∀ s t : T, v s t = if s = t then 1 else 0)
    (boolean_component_weight : ∀ s, ∀ i ∉ T, ∑ j, v s j * aeval x (pderiv j (poly_ring i)) = 0) :
    bounded_height_framework.V.algebraic_independence_bounding.trivial_square_zero_spec (build_polynomials T poly_ring witt_index_inr_inr_inr_inl z) (eval_extended_assignment T x z) (jacobian_matrix_entry_schmidt_bunnell_jacobian T v witt_index_inr_inr_inr_inl z) := by
  have hcomp := eval_extended_composes_to_x T (r := r) x z
  refine ⟨?_, ?_, fun s t => rfl, ?_⟩
  · rintro (i | ⟨b, l, _ | _⟩)
    · simp [build_polynomials, aeval_rename, hcomp, hx.1 i i.2]
    · by_cases hb : z b = 0
      · simp [build_polynomials, hb, embed_aux_variable, eval_extended_assignment]
      · simp only [build_polynomials, hb, ↓reduceIte, map_sub, map_mul, aeval_X, eval_extended_at_inl, hxc,
          embed_aux_variable]
        change z b * (z l / z b) - z l = 0
        rw [mul_div_cancel₀ _ hb, sub_self]
    · simp [build_polynomials, embed_aux_variable, eval_extended_assignment]
  · intro det_bound_divisibility
    obtain ⟨u, hu, h_mul_vec_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det_bound_divisibility
    apply hu
    have height_bound_bilinear : ∀ j,
        ∑ k, aeval (eval_extended_assignment T x z) (pderiv (.inr k) (build_polynomials T poly_ring witt_index_inr_inr_inr_inl z j)) * u k = 0 :=
      fun j => by simpa [Matrix.mulVec, dotProduct] using congrFun h_mul_vec_zero j
    have germ_weighted_count : ∀ i, u (.inl i) = 0 := by
      have hw := hx.2 (fun l => if h : l ∈ T then 0 else u (.inl ⟨l, h⟩))
        (fun l hl => by simp [hl])
        (fun i hi => by
          have h := height_bound_bilinear (.inl ⟨i, hi⟩)
          rw [Fintype.sum_sum_type] at h
          simp only [build_polynomials, aeval_pderiv_not_in_T_variable, pderiv_rename_aux_variable_zero, map_zero, zero_mul,
            Finset.sum_const_zero, add_zero] at h
          rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
            Finset.sum_eq_zero (fun k _ => by simp [k.2]), zero_add, ← h]
          exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => by simp [k.2, mul_comm])
      intro i
      simpa [i.2] using congrFun hw i
    have hquot : ∀ b l, u (.inr (b, l, false)) = 0 := by
      intro b l
      have h := height_bound_bilinear (.inr (b, l, false))
      rw [Fintype.sum_sum_type] at h
      by_cases hb : z b = 0
      · simpa [build_polynomials, hb, embed_aux_variable, -pderiv_X, aeval_pderiv_X, germ_weighted_count] using h
      · simpa [build_polynomials, hb, embed_aux_variable, -pderiv_X, aeval_pderiv_X, Derivation.leibniz, germ_weighted_count,
          embedding_not_inr_inr, eval_extended_at_inl, hxc] using h
    have hshift : ∀ b l, u (.inr (b, l, true)) = 0 := by
      intro b l
      have h := height_bound_bilinear (.inr (b, l, true))
      rw [Fintype.sum_sum_type] at h
      simpa [build_polynomials, embed_aux_variable, -pderiv_X, aeval_pderiv_X, germ_weighted_count, hquot, Finset.sum_sub_distrib,
        sub_mul] using h
    funext j
    rcases j with i | ⟨b, l, _ | _⟩
    · exact germ_weighted_count i
    · exact hquot b l
    · exact hshift b l
  · intro s j
    rcases j with i | ⟨b, l, _ | _⟩
    · simp only [build_polynomials]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [aeval_pderiv_T_variable, aeval_pderiv_not_in_T_variable, pderiv_rename_aux_variable_zero, map_zero,
        mul_zero, Finset.sum_const_zero, add_zero]
      have h := boolean_component_weight s i i.2
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h
      rw [← h]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun t _ => ?_
        rw [hv1]
        rfl
      · exact Fintype.sum_equiv (Equiv.refl _) _ _ fun k => rfl
    · by_cases hb : z b = 0
      · simp [build_polynomials, hb, embed_aux_variable, -pderiv_X, aeval_pderiv_X, jacobian_matrix_entry_schmidt_bunnell_jacobian]
      · simp only [build_polynomials, hb, ↓reduceIte, embed_aux_variable, map_sub, Derivation.leibniz, smul_eq_mul,
          map_add, map_mul, aeval_X, eval_extended_at_inl, hxc, aeval_pderiv_X, mul_ite, mul_one,
          mul_zero, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, jacobian_at_embedding_recovers_v T v witt_index_inr_inr_inr_inl z hv1]
        change (v s (witt_index_inr_inr_inr_inl l) - z l / z b * v s (witt_index_inr_inr_inr_inl b)) / z b * z b + v s (witt_index_inr_inr_inr_inl b) * (z l / z b) -
          v s (witt_index_inr_inr_inr_inl l) = 0
        field_simp
        ring
    · simp [build_polynomials, embed_aux_variable, -pderiv_X, aeval_pderiv_X, jacobian_matrix_entry_schmidt_bunnell_jacobian, mul_sub,
        Finset.sum_sub_distrib]

omit [Fintype ι] in
theorem degree_bound_preserved_schmidt_bunnell_jacobian (T : Finset ι) (poly_ring : ι → MvPolynomial ι ℤ) {m : ℕ}
    (hm : ∀ i ∉ T, bounded_height_number_field_structure m (poly_ring i)) {r : ℕ} (witt_index_inr_inr_inr_inl : Fin (r + 1) → ι) (z : Fin (r + 1) → F)
    (j : extended_index_type_schmidt_bunnell_jacobian ι T r) : bounded_height_number_field_structure (m + 3) (build_polynomials T poly_ring witt_index_inr_inr_inr_inl z j) := by
  rcases j with i | ⟨b, l, _ | _⟩
  · exact ((hm i i.2).rename _).mono (by omega)
  · by_cases hb : z b = 0
    · simp only [build_polynomials, hb, ↓reduceIte]
      exact (poly_variable_degree_bound _).mono (by omega)
    · simp only [build_polynomials, hb, ↓reduceIte]
      exact (((poly_variable_degree_bound _).mul (poly_variable_degree_bound _)).sub_2 ((poly_variable_degree_bound _).mono (by norm_num))).mono
        (by omega)
  · exact (((poly_variable_degree_bound _).sub_2 (one_is_approximable_at_every_degree 1)).sub_2 ((poly_variable_degree_bound _).mono (by norm_num))).mono
      (by omega)

theorem card_sum_type_with_indexed_family (T : Finset ι) (r : ℕ) :
    Fintype.card (T ⊕ extended_index_type_schmidt_bunnell_jacobian ι T r) = Fintype.card ι + 2 * (r + 1) ^ 2 := by
  have hT := Finset.card_le_univ T
  have hr : (r + 1) * ((r + 1) * 2) = 2 * (r + 1) ^ 2 := by ring
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_coe, Fintype.card_subtype_compl]
  omega

end valuation_height_bounds_4.derivations_and_power_series_independence.schmidt_bunnell_jacobian
