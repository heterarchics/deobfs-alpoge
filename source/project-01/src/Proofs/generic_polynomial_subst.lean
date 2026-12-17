import Proofs.auxiliary_polynomial_deriv

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.generic_polynomial_substitution
open MvPolynomial bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open Fintype (card)

private lemma aeval_subst_composition {π ι K : Type} [Field K] (p : π → K) (w : ι → K) (F : MvPolynomial (π ⊕ ι) ℤ) :
    aeval w (subst p F) = aeval (Sum.elim p w) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst, map_mul] at hF ⊢
    rw [hF]
    rcases i with k | j <;> simp

private lemma pderiv_subst_commute_jacobian_degree_bounds {π ι K : Type} [Field K] (p : π → K) (F : MvPolynomial (π ⊕ ι) ℤ) (j : ι) :
    pderiv j (subst p F) = subst p (pderiv (.inr j) F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
  | mul_X F i hF =>
    simp only [subst] at hF ⊢
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, hF]
    rcases i with k | l <;> simp [Pi.single_apply]

private lemma height_rename_height_degree_bounds_2 {α β : Type} {g : ℕ} {e : α → β} (he : Function.Injective e) {P : MvPolynomial α ℤ}
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename e P) := by
  classical
  refine ⟨(totalDegree_rename_le e P).trans hP.1, ?_⟩
  rw [support_rename_of_injective he, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective he h]
  simpa [coeff_rename_mapDomain e he] using hP.2

private lemma coeff_bound_variable_coefficient_bound_shift {α : Type} {g : ℕ} (h : 1 ≤ g) (i : α) : bounded_height_number_field_conditions g (X i : MvPolynomial α ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact h, ?_⟩
  simpa [support_X, coeff_X] using Nat.one_le_two_pow

variable {σ ν : Type} [Fintype σ] [Fintype ν] (d r : ℕ) (R : Fin r → MvPolynomial (Option σ) ℤ) (n : σ → ℕ)
  (f : ν → Fin r)

def rho_def : σ ⊕ ν → MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ
  | .inl s => aux_polynomial_def d (n s) s (.inl s)
  | .inr u => rename .inr (rename (fun o : Option σ => o.elim (.inr u) .inl) (R (f u)))

omit [Fintype σ] [Fintype ν] in
theorem combined_polynomials_are_generic (hB : polynomial_l1_norm_height) {g : ℕ} (hn : ∀ s, n s ≤ d) (hR : ∀ l, bounded_height_number_field_conditions g (R l))
    (hg : 2 * d + 1 ≤ g) (i : σ ⊕ ν) : bounded_height_number_field_conditions g (rho_def d r R n f i) := by
  have h_aeval_eq_15 := fun (α β : Type) (P : MvPolynomial α ℤ) => (hB α β g g P 0).2.2.2.2.2.2.2.2.2.1
  rcases i with s | u
  · exact (hB _ Unit (2 * d + 1) g (aux_polynomial_def d (n s) s (Sum.inl s) : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) 0).1 hg
      (aux_poly_satisfies_property d hB (hn s) s _)
  · exact h_aeval_eq_15 _ _ _ (h_aeval_eq_15 _ _ _ (hR _) _) _

theorem combined_map_satisfies {K : Type} [Field K] (p : σ × Fin d → K) (w : σ ⊕ ν → K)
    (exists_orthogonal_nilpotent_element : ∀ s, aeval (Sum.elim p w) (aux_polynomial_def d (n s) s (.inl s)) = 0)
    (sep_poly_cond : ∀ s, aeval (Sum.elim p w) (pderiv (.inr (.inl s)) (aux_polynomial_def d (n s) s (.inl s))) ≠ 0)
    (hR : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (R (f u)) = 0)
    (hR' : ∀ u, aeval (fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl)) (pderiv none (R (f u))) ≠ 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding ∅ (fun i => subst p (rho_def d r R n f i)) w := by
  classical
  have key : ∀ (F : MvPolynomial ((σ × Fin d) ⊕ (σ ⊕ ν)) ℤ) (l : σ ⊕ ν),
      aeval w (pderiv l (subst p F)) = aeval (Sum.elim p w) (pderiv (.inr l) F) := fun F l => by
    rw [pderiv_subst_commute_jacobian_degree_bounds, aeval_subst_composition]
  have hinj : ∀ u : ν, Function.Injective (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) := by
    intro u o o' h
    rcases o with _ | s <;> rcases o' with _ | s' <;> simp_all
  have existence_special_eigenvector : ∀ u : ν, (Sum.elim p w ∘ Sum.inr) ∘ (fun o : Option σ => o.elim (Sum.inr u) Sum.inl : Option σ → σ ⊕ ν) =
      fun o : Option σ => o.elim (w (.inr u)) (w ∘ .inl) := by
    intro u; funext o; rcases o with _ | s <;> rfl
  refine ⟨fun i _ => ?_, fun v _ ratio_le_sum_cross => ?_⟩
  · rw [aeval_subst_composition]
    rcases i with s | u
    · exact exists_orthogonal_nilpotent_element s
    · simp only [rho_def, aeval_rename, Function.comp_assoc]
      rw [← Function.comp_assoc, existence_special_eigenvector]
      exact hR u
  · have hs : ∀ s, v (.inl s) = 0 := by
      intro s
      have h := ratio_le_sum_cross (.inl s) (by simp)
      rw [Fintype.sum_eq_single (Sum.inl s)] at h
      · rw [key] at h
        exact (mul_eq_zero.mp h).resolve_right (sep_poly_cond s)
      · intro l hl
        rw [key]
        simp only [rho_def]
        rw [aux_poly_partial_deriv_zero d (n s) s hl]
        simp
    funext i
    rcases i with s | u
    · exact hs s
    · have h := ratio_le_sum_cross (.inr u) (by simp)
      have hd : ∀ l : σ ⊕ ν, pderiv (Sum.inr l) (rho_def d r R n f (.inr u)) =
          rename Sum.inr (pderiv l (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u)))) :=
        fun l => pderiv_rename Sum.inr_injective l _
      rw [Fintype.sum_eq_single (Sum.inr u)] at h
      · rw [key, hd] at h
        have h2 : pderiv (Sum.inr u) (rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (R (f u))) =
            rename (fun o : Option σ => o.elim (Sum.inr u) Sum.inl) (pderiv none (R (f u))) :=
          pderiv_rename (hinj u) none _
        rw [h2, aeval_rename, aeval_rename, existence_special_eigenvector] at h
        exact (mul_eq_zero.mp h).resolve_right (hR' u)
      · intro l hl
        rcases l with s | u'
        · rw [hs s, zero_mul]
        · rw [key, hd, pderiv_eq_zero_of_notMem_vars, map_zero, map_zero, mul_zero]
          intro hmem
          obtain ⟨o, -, ho⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
          rcases o with _ | s
          · exact hl (congrArg Sum.inr (Sum.inr_injective ho).symm)
          · exact Sum.inl_ne_inr ho

theorem existence_of_vanishing_polynomial_generic_polynomial_substitution {K : Type} [Field K] [CharZero K] {a g : ℕ} {G : ℕ → ℕ}
    (hE : four_distinct_indices.jacobian_determinant_valuation_bounds a G) (p : σ × Fin d → K) (w : σ ⊕ ν → K) (hcard : card σ + card ν ≤ 2 * a)
    (hg : ∀ i, bounded_height_number_field_conditions g (rho_def d r R n f i)) (h1 : 1 ≤ g) (he : jacobian_nondegeneracy_algebraic_independence_bounding ∅ (fun i => subst p (rho_def d r R n f i)) w)
    (t : σ ⊕ ν) : ∃ P : MvPolynomial ((σ × Fin d) ⊕ Option (Fin 0)) ℤ, bounded_height_number_field_conditions (G g) P ∧ subst p P ≠ 0 ∧
      aeval (Sum.elim p fun o : Option (Fin 0) => o.elim (w t) Fin.elim0) P = 0 := by
  classical
  obtain ⟨P, hPb, hP0, hPe⟩ := hE g K K (σ × Fin d) (σ ⊕ ν) p ∅ (rho_def d r R n f) (X (.inr t)) w
    (by rw [Fintype.card_sum]; exact hcard) hg (coeff_bound_variable_coefficient_bound_shift h1 _) he
  let e : (∅ : Finset (σ ⊕ ν)) → Fin 0 := fun x => (Finset.notMem_empty _ x.2).elim
  have coroot_commutes_with_other_e : Function.Injective e := fun x => (Finset.notMem_empty _ x.2).elim
  have h_map_injective : Function.Injective (Option.map e) := Option.map_injective coroot_commutes_with_other_e
  have hm : Function.Injective (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) := Sum.map_injective.2 ⟨Function.injective_id, h_map_injective⟩
  refine ⟨rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) P, height_rename_height_degree_bounds_2 hm hPb, ?_, ?_⟩
  · have hs : ∀ Q : MvPolynomial ((σ × Fin d) ⊕ Option (∅ : Finset (σ ⊕ ν))) ℤ,
        subst p (rename (Sum.map (id : σ × Fin d → σ × Fin d) (Option.map e)) Q) = rename (Option.map e) (subst p Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp [subst]
      | add F F' hF hF' => simp only [subst, map_add] at hF hF' ⊢; rw [hF, hF']
      | mul_X F i hF =>
        simp only [subst, map_mul] at hF ⊢
        rw [hF]
        rcases i with k | o <;> simp
    rw [hs]
    intro h0
    exact hP0 (rename_injective _ h_map_injective (by rw [h0, map_zero]))
  · rw [aeval_subst_composition] at hPe
    rw [aeval_rename]
    convert hPe using 3
    funext x
    rcases x with k | _ | ⟨t', ht'⟩
    · rfl
    · simp [subst]
    · simp at ht'

end bounded_height_framework_2.V.height_bound_roth_theorem.generic_polynomial_substitution
