import Proofs.matrix_poly_differential_ops
noncomputable section
open MvPolynomial derivation_frame_existence
namespace ideal_saturation_main_theorems.uniform_bounded_choice
variable {s N d : ℕ} {A : Type} [CommRing A]
def weighted_root_sum : approximate_eigen_valuation s N A →ₐ[A] MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A) := aeval fun q => Fin.cases (C (X q.2)) (fun l => X (l, q.2)) q.1
theorem flatten_coeff_extracted (F : approximate_eigen_valuation s N A) (β : index_data_structure s N d) : logHeight_sum_bound d F β = (weighted_root_sum F).coeff β.1 := rfl
theorem flatten_maps_zero_variable_to_constant (i : Fin N) : weighted_root_sum (X (0, i) : approximate_eigen_valuation s N A) = C (X i) := aeval_X _ _
theorem is_order_1_smooth (l : Fin s) (i : Fin N) : weighted_root_sum (X (l.succ, i) : approximate_eigen_valuation s N A) = X (l, i) := aeval_X _ _
theorem flatten_maps_constant_to_constant (a : A) : weighted_root_sum (C a : approximate_eigen_valuation s N A) = C (C a) := aeval_C _ _
def ex (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) : tree_node_tree_pullback_submodule s N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun q => Fin.cases (α q.2) (fun l => β (l, q.2)) q.1
theorem extend_at_zero (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (i : Fin N) : ex β α (0, i) = α i := rfl
theorem extend_cd_zero_one (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (l : Fin s) (i : Fin N) : ex β α (l.succ, i) = β (l, i) := rfl
theorem ex_is_surjective (γ : tree_node_tree_pullback_submodule s N →₀ ℕ) : ∃ β α, ex β α = γ :=
  ⟨Finsupp.equivFunOnFinite.symm fun q => γ (q.1.succ, q.2), Finsupp.equivFunOnFinite.symm fun i => γ (0, i),
    Finsupp.ext fun ⟨l, i⟩ => Fin.cases rfl (fun _ => rfl) l⟩
theorem ex_is_injective {β β' : Fin s × Fin N →₀ ℕ} {α α' : Fin N →₀ ℕ} (h : ex β α = ex β' α') : β = β' ∧ α = α' :=
  ⟨Finsupp.ext fun q => DFunLike.congr_fun h (q.1.succ, q.2), Finsupp.ext fun i => DFunLike.congr_fun h (0, i)⟩
theorem ring_hom_monomial (β : Fin s × Fin N →₀ ℕ) (α : Fin N →₀ ℕ) (c : A) : weighted_root_sum (monomial (ex β α) c) = monomial β (monomial α c) := by
  simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, map_pow, Fintype.prod_prod_type, Fin.prod_univ_succ, flatten_maps_zero_variable_to_constant, is_order_1_smooth, flatten_maps_constant_to_constant, extend_at_zero, extend_cd_zero_one,
    mul_assoc]
theorem eval_tuple (F : approximate_eigen_valuation s N A) (β α) : ((weighted_root_sum F).coeff β).coeff α = F.coeff (ex β α) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq]
  | monomial γ c =>
    obtain ⟨β', α', rfl⟩ := ex_is_surjective γ
    rw [ring_hom_monomial, coeff_monomial, coeff_monomial]
    by_cases h : β' = β
    · subst h
      rw [if_pos rfl, coeff_monomial]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => (ex_is_injective h).2⟩ rfl rfl
    · rw [if_neg h, if_neg fun e => h (ex_is_injective e).1]
      rfl
theorem wt {σ : Type} [Fintype σ] (β : σ →₀ ℕ) : Finsupp.weight (1 : σ → ℕ) β = ∑ i, β i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
theorem ex_mem_degree_sum {β : Fin s × Fin N →₀ ℕ} {α : Fin N →₀ ℕ} (h : ex β α ∈ column_degree_d_exponent_finset s N d) : ∑ i, α i = d ∧ ∑ q, β q = s * d := by
  have := (Finset.mem_filter.1 h).2
  refine ⟨this 0, ?_⟩
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun l _ => show ∑ i, β (l, i) = d from this l.succ]
  simp
theorem hom {F : approximate_eigen_valuation s N A} (h : support_bounded_by_degree_ideal_saturation_main_theorems d F) : (weighted_root_sum F).IsHomogeneous (s * d) := fun β n => by
  obtain ⟨α, hα⟩ := ne_zero_iff.1 n
  exact (wt β).trans (ex_mem_degree_sum (h (mem_support_iff.2 (eval_tuple F β α ▸ hα)))).2
theorem card_product_bound_T {F : approximate_eigen_valuation s N A} (h : (weighted_root_sum F).IsHomogeneous (s * d)) (T : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A) (β) :
    T ((weighted_root_sum F).coeff β) ∈ Submodule.span A (Set.range fun β => T (logHeight_sum_bound d F β)) := by
  by_cases z : (weighted_root_sum F).coeff β = 0
  · rw [z, map_zero]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(wt β).symm.trans (h z), Finset.subset_univ _⟩⟩, rfl⟩
def substitution_hom (g : Matrix (Fin N) (Fin N) A) : MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A) →ₐ[exponential_map_posdef N A] MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A) :=
  aeval fun q => map C (∑ j, C (g q.2 j) * X (q.1, j))
theorem coeff_preserved_in_submodule (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A)} {U : Submodule A (exponential_map_posdef N A)} (h : ∀ β, Q.coeff β ∈ U) (β) :
    (substitution_hom g Q).coeff β ∈ U := by
  rw [substitution_hom, aeval_def, eval₂_eq', coeff_sum]
  refine sum_mem fun γ _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [algebraMap_eq, coeff_C_mul, coeff_map, mul_comm, C_mul']
  exact U.smul_mem _ (h γ)
theorem linear_substitution_inverse {g h : Matrix (Fin N) (Fin N) A} (e : g * h = 1) (Q : MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A)) : substitution_hom h (substitution_hom g Q) = Q := by
  refine AlgHom.congr_fun (φ₁ := (substitution_hom h).comp (substitution_hom g)) (φ₂ := AlgHom.id _ _) (algHom_ext fun q => ?_) Q
  simp only [substitution_hom, AlgHom.comp_apply, aeval_X, map_sum, map_mul, map_C, map_X, aeval_C, algebraMap_eq, AlgHom.id_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum, ← Matrix.mul_apply, e, Matrix.one_apply]
  rw [Finset.sum_eq_single q.2 (fun j _ n => by simp [n.symm]) (by simp)]
  simp
theorem linear_substitution_preserves_homogeneity_multivariate_poly_flattening (g : Matrix (Fin N) (Fin N) A) {Q : MvPolynomial (Fin s × Fin N) (exponential_map_posdef N A)} {n : ℕ} (h : Q.IsHomogeneous n) : (substitution_hom g Q).IsHomogeneous n :=
  one_mul n ▸ h.aeval _ fun q => IsHomogeneous.map (IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ _) _
def pointwise_subset_of_family_eq (g : Matrix (Fin N) (Fin N) A) : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A := aeval fun i => ∑ j, C (g i j) * X j
theorem substitution_commutes_with_extraction (g : Matrix (Fin N) (Fin N) A) (F : approximate_eigen_valuation s N A) : weighted_root_sum (matrix_substitution_polynomial g F) = substitution_hom g (map (pointwise_subset_of_family_eq g : exponential_map_posdef N A →+* exponential_map_posdef N A) (weighted_root_sum F)) := by
  unfold matrix_substitution_polynomial
  induction F using MvPolynomial.induction_on with
  | C a => simp [flatten_maps_constant_to_constant, substitution_hom, pointwise_subset_of_family_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp =>
    obtain ⟨l, i⟩ := q
    simp only [map_mul, hp]
    refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [flatten_maps_zero_variable_to_constant, is_order_1_smooth, flatten_maps_constant_to_constant, substitution_hom, pointwise_subset_of_family_eq]
theorem pderiv_rename_some_eq_zero (F : approximate_eigen_valuation s N A) (i : Fin N) (β) : (weighted_root_sum (pderiv (0, i) F)).coeff β = pderiv i ((weighted_root_sum F).coeff β) := by
  ext α
  rw [eval_tuple, coeff_pderiv, coeff_pderiv, eval_tuple, extend_at_zero]
  refine congrArg (F.coeff · * _) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [extend_at_zero, extend_cd_zero_one, Finsupp.single_apply, (Fin.succ_ne_zero _).symm]
theorem pderiv_coeff_shift_formula (F : approximate_eigen_valuation s N A) (l : Fin s) (i : Fin N) (β) :
    (weighted_root_sum (pderiv (l.succ, i) F)).coeff β = ((β (l, i) : A) + 1) • (weighted_root_sum F).coeff (β + Finsupp.single (l, i) 1) := by
  ext α
  rw [eval_tuple, coeff_pderiv, MvPolynomial.coeff_smul, eval_tuple, extend_cd_zero_one, smul_eq_mul, mul_comm]
  refine congrArg (_ * F.coeff ·) (Finsupp.ext fun ⟨l, j⟩ => Fin.cases ?_ (fun l => ?_) l) <;>
    simp [extend_at_zero, extend_cd_zero_one, Finsupp.single_apply]
theorem from_avg : d_operator_axioms := by
  classical
  refine fun s N d => ⟨⟨fun β => ex β.1, fun γ h => ?_, fun A _ F β => eval_tuple F β.1⟩, fun A _ F h => ⟨fun β α n =>
    (wt α).trans (ex_mem_degree_sum (h (mem_support_iff.2 (eval_tuple F β.1 α ▸ n)))).1, fun g => le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun Y β => ?_⟩⟩
  · obtain ⟨β, α, rfl⟩ := ex_is_surjective γ
    exact ⟨⟨β, Finset.mem_finsuppAntidiag.2 ⟨(ex_mem_degree_sum h).2, Finset.subset_univ _⟩⟩, α, rfl⟩
  · rintro _ ⟨β, rfl⟩
    rw [flatten_coeff_extracted, substitution_commutes_with_extraction]
    exact coeff_preserved_in_submodule _ (fun β => by rw [coeff_map]; exact card_product_bound_T (hom h) (pointwise_subset_of_family_eq g.val) β) _
  · rintro _ ⟨β, rfl⟩
    have := coeff_preserved_in_submodule (g⁻¹).val (card_product_bound_T (F := matrix_substitution_polynomial g.val F) (d := d) (substitution_commutes_with_extraction g.val F ▸ linear_substitution_preserves_homogeneity_multivariate_poly_flattening _ ((hom h).map _)) (AlgHom.id _ _)) β.1
    rwa [substitution_commutes_with_extraction, linear_substitution_inverse g.mul_inv, coeff_map] at this
  · simp only [flatten_coeff_extracted, matrix_differential_operator_ideal_saturation_main_theorems, H_det_one, Fin.sum_univ_succ, map_add, map_sum, map_mul, flatten_maps_constant_to_constant, flatten_maps_zero_variable_to_constant, is_order_1_smooth, MvPolynomial.coeff_add, coeff_sum, coeff_C_mul, pderiv_rename_some_eq_zero,
      add_sub_cancel_left]
    refine sum_mem fun l _ => sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [C_mul', coeff_X_mul']
    split_ifs
    · rw [pderiv_coeff_shift_formula]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (card_product_bound_T (hom h) (AlgHom.id _ _) _))
    · exact Submodule.smul_mem _ _ (zero_mem _)
end ideal_saturation_main_theorems.uniform_bounded_choice
