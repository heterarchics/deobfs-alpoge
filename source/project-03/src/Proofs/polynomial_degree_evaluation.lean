module
public import Proofs.empty_module_21
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.matrix_filtration_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem injective_precomposition_preserves_nonvanishing {α β F : Type} [CommRing F] {e : ℕ} {f : α → β} (hf : Function.Injective f)
    {t : β → F} (h : ¬ has_small_degree_annihilator e t) : ¬ has_small_degree_annihilator e (t ∘ f) := by
  rintro ⟨H, hH, hb, hz⟩
  refine h ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    polynomial_l1_norm_height.rename_preserves_bound_admissible_structure_main_existence hb f, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem map_total_degree_leq {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

private def evaluate_alpha_block {α σ F : Type} [Field F] (y : α → F) (H : MvPolynomial (α ⊕ σ) ℤ) : MvPolynomial σ F :=
  map (aeval y).toRingHom (sumAlgEquiv ℤ σ α (rename Sum.swap H))

private theorem evaluate_alpha_block_correct {α σ F : Type} [Field F] (y : α → F) (x : σ → F) (H : MvPolynomial (α ⊕ σ) ℤ) :
    eval x (evaluate_alpha_block y H) = aeval (Sum.elim y x) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [evaluate_alpha_block]
  | add p q hp hq => simp only [evaluate_alpha_block, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [evaluate_alpha_block, map_mul] at hp ⊢
    rw [hp]
    rcases i with a | s <;> simp

private theorem nonvanishing_preserved_under_partial_eval {α σ F : Type} [Field F] {e : ℕ} {y : α → F} (hy : ¬ has_small_degree_annihilator e y)
    {H : MvPolynomial (α ⊕ σ) ℤ} (hH : H ≠ 0) (hb : main_estimates_and_descent e H) : evaluate_alpha_block y H ≠ 0 := by
  intro h0
  have hG : sumAlgEquiv ℤ σ α (rename Sum.swap H) ≠ 0 := by
    intro h
    apply hH
    apply rename_injective _ Sum.swap_leftInverse.injective
    apply (sumAlgEquiv ℤ σ α).injective
    rw [h, map_zero, map_zero]
  obtain ⟨n, hn⟩ := ne_zero_iff.1 hG
  refine hy ⟨_, hn, polynomial_l1_norm_height.sumAlgEquiv_coeff (polynomial_l1_norm_height.rename_preserves_bound_admissible_structure_main_existence hb _) n, ?_⟩
  have := congrArg (fun P : MvPolynomial σ F => P.coeff n) h0
  rw [evaluate_alpha_block, coeff_map] at this
  simpa using this

private theorem partial_eval_total_degree_bound {α σ F : Type} [Fintype α] [Fintype σ] [Field F] (y : α → F)
    (H : MvPolynomial (α ⊕ σ) ℤ) : (evaluate_alpha_block y H).totalDegree ≤ H.totalDegree := by
  refine (map_total_degree_leq _ _).trans ?_
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (mem_support_iff.1 hn)
  rw [polynomial_l1_norm_height.sumAlgEquiv_coeff_coeff_polynomial_l1_norm_height] at hb
  have hle := le_totalDegree (mem_support_iff.2 hb)
  have h_aeval_eq_9 := totalDegree_rename_le Sum.swap H
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hle
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr] at hle
  omega

private def reconstruct_mv_polynomial_from_coeffs {V : Type} [Fintype V] [DecidableEq V] (e : ℕ)
    (c : (V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) : MvPolynomial V ℤ :=
  ∑ a, monomial (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)) (c a : ℤ)

private theorem bounded_degree_polynomial_representable {V : Type} [Fintype V] [DecidableEq V] {e : ℕ} {H : MvPolynomial V ℤ}
    (hb : main_estimates_and_descent e H) : ∃ c, reconstruct_mv_polynomial_from_coeffs e c = H := by
  have hc : ∀ m, H.coeff m ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hb.2
      have h2 : |H.coeff m| ≤ 2 ^ e := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      exact Finset.mem_Icc.2 (abs_le.1 h2)
    · rw [notMem_support_iff.1 hm]
      exact Finset.mem_Icc.2 ⟨by simp, by positivity⟩
  refine ⟨fun a => ⟨H.coeff (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)), hc _⟩, ?_⟩
  ext m
  simp only [reconstruct_mv_polynomial_from_coeffs, coeff_sum, coeff_monomial]
  by_cases hm : H.coeff m = 0
  · rw [hm]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · rw [h, hm]
    · rfl
  · have total_coeff_degree : ∀ v, m v < e + 1 := by
      intro v
      have h1 := le_totalDegree (mem_support_iff.2 hm)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      have h2 := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have := hb.1
      omega
    rw [Finset.sum_eq_single (fun v => ⟨m v, total_coeff_degree v⟩)]
    · have hm' : (Finsupp.equivFunOnFinite.symm fun v => ((⟨m v, total_coeff_degree v⟩ : Fin (e + 1)) : ℕ)) = m := by
        ext v
        simp
      simp only [hm', ite_true]
    · intro a _ ha
      split_ifs with h
      · refine absurd ?_ ha
        funext v
        apply Fin.ext
        simpa using DFunLike.congr_fun h v
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem coefficient_grid_cardinality (V : Type) [Fintype V] [DecidableEq V] (e : ℕ) :
    Fintype.card ((V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) =
      (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
  congr 1
  have : (2 ^ e + 1 - -(2 ^ e) : ℤ) = ((2 ^ (e + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem bounded_set_degree_monotone {σ ν F : Type} [Fintype σ] [Field F] {M N : ℕ} (h : M ≤ N)
    {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (hT : hom_dense_approximation N T) : hom_dense_approximation M T :=
  fun H hH hd => hT H hH (hd.trans h)

private theorem bounded_point_existence {α σ ν F : Type} [Fintype α] [Fintype σ] [Field F] {e : ℕ} {y : α → F}
    (hy : ¬ has_small_degree_annihilator e y) {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))}
    (hT : hom_dense_approximation (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ)) T) :
    ∃ p ∈ T, ¬ has_small_degree_annihilator e (Sum.elim y fun s => p.1 (.inl s)) := by
  classical
  let Q : MvPolynomial σ F := ∏ c : (α ⊕ σ → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e),
    if reconstruct_mv_polynomial_from_coeffs e c ≠ 0 ∧ main_estimates_and_descent e (reconstruct_mv_polynomial_from_coeffs e c) then evaluate_alpha_block y (reconstruct_mv_polynomial_from_coeffs e c) else 1
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => by
    split_ifs with h
    exacts [nonvanishing_preserved_under_partial_eval hy h.1 h.2, one_ne_zero]
  have total_coeff_degree : Q.totalDegree ≤ e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ) := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun c _ => ?_).trans ?_)
    · split_ifs with h
      exacts [(partial_eval_total_degree_bound y _).trans h.2.1, by simp]
    · rw [Finset.card_univ, coefficient_grid_cardinality, smul_eq_mul, mul_comm, Fintype.card_sum]
  obtain ⟨p, hp, kernel_nonzero⟩ := hT Q hQ total_coeff_degree
  refine ⟨p, hp, ?_⟩
  rintro ⟨H, hH, hb, hz⟩
  obtain ⟨c, rfl⟩ := bounded_degree_polynomial_representable hb
  apply kernel_nonzero
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  simp only [ne_eq, hH, not_false_eq_true, hb, and_self, ite_true, evaluate_alpha_block_correct]
  exact hz

private def sum_fin_sigma_reassoc (U σ : Type) (r : ℕ) : U ⊕ Fin (r + 1) × σ → (U ⊕ Fin r × σ) ⊕ σ
  | .inl u => .inl (.inl u)
  | .inr (i, s) => Fin.lastCases (.inr s) (fun j => .inl (.inr (j, s))) i

private theorem sum_fin_sigma_reassoc_injective (U σ : Type) (r : ℕ) : Function.Injective (sum_fin_sigma_reassoc U σ r) := by
  intro a b h
  rcases a with u | ⟨i, s⟩ <;> rcases b with u' | ⟨i', s'⟩
  · simpa [sum_fin_sigma_reassoc] using h
  · induction i' using Fin.lastCases <;> simp [sum_fin_sigma_reassoc] at h
  · induction i using Fin.lastCases <;> simp [sum_fin_sigma_reassoc] at h
  · induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp_all [sum_fin_sigma_reassoc]

theorem multiple_solution_extension_main : multiple_solution_extension := by
  intro e r U σ ν F _ _ _ z T hz hT
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have := injective_precomposition_preserves_nonvanishing (f := Sum.elim id fun q : Fin 0 × σ => q.1.elim0) (fun a b _ => by
      rcases a with u | ⟨i, _⟩
      · rcases b with u' | ⟨i', _⟩
        · simpa using ‹_›
        · exact i'.elim0
      · exact i.elim0) hz
    refine cast (congrArg (fun t => ¬ has_small_degree_annihilator e t) ?_) this
    funext x
    rcases x with u | ⟨i, _⟩
    · rfl
    · exact i.elim0
  | succ r ih =>
    have hle : e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ) ≤
        e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + (r + 1) * Fintype.card σ) := by
      gcongr
      all_goals omega
    obtain ⟨p, hp, hex⟩ := ih (bounded_set_degree_monotone hle hT)
    obtain ⟨q, hq, bounded_point_exists⟩ := bounded_point_existence hex (T := T) (by
      convert hT using 4
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring)
    refine ⟨Fin.snoc (α := fun _ => (σ ⊕ ν → F) × (σ → σ ⊕ ν → F)) p q, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases <;> simp [hp, hq]
    · have := injective_precomposition_preserves_nonvanishing (sum_fin_sigma_reassoc_injective U σ r) bounded_point_exists
      refine cast (congrArg (fun t => ¬ has_small_degree_annihilator e t) ?_) this
      funext x
      rcases x with u | ⟨i, s⟩
      · rfl
      · induction i using Fin.lastCases <;> simp [sum_fin_sigma_reassoc]

end valuation_height_bounds_3.matrix_filtration_data
