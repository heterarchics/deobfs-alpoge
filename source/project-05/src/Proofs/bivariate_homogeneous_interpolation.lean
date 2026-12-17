module
public import Proofs.hilbert_irreducibility_chain
public import Proofs.homogeneous_scaling_projectivization

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open MvPolynomial

namespace bivariate_homogeneous_polynomials

variable {F : Type} [Field F] {δ : ℕ}

def bidegree_pair (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem bidegree_pair_fst (i : Fin (δ + 1)) : bidegree_pair δ i 0 = i := by simp [bidegree_pair]

theorem bidegree_pair_snd (i : Fin (δ + 1)) : bidegree_pair δ i 1 = δ - i := by simp [bidegree_pair]

theorem bidegree_pair_injective : Function.Injective (bidegree_pair δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [bidegree_pair_fst] at h0
  exact Fin.ext h0

theorem homogeneous_coeff_bidegree_is_pair {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, bidegree_pair δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [bidegree_pair]; omega

def interpolate_homogeneous_poly (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (bidegree_pair δ i) (c i)

theorem interpolate_homogeneous_coeff_extract (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (interpolate_homogeneous_poly c).coeff (bidegree_pair δ i) = c i := by
  simp [interpolate_homogeneous_poly, coeff_monomial, bidegree_pair_injective.eq_iff]

theorem interpolate_homogeneous_is_homogeneous (c : Fin (δ + 1) → F) : (interpolate_homogeneous_poly c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [bidegree_pair, map_add, Finsupp.degree_single]
  omega

theorem eval_univariate_poly_eq_sum (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (interpolate_homogeneous_poly c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [interpolate_homogeneous_poly, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, bidegree_pair_fst,
    bidegree_pair_snd]
  simp

theorem homogeneous_poly_eq_coeff_reconstruction {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = interpolate_homogeneous_poly fun i => p.coeff (bidegree_pair δ i) := by
  ext m
  by_cases h : ∃ i, bidegree_pair δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [interpolate_homogeneous_coeff_extract]
  · have h1 : p.coeff m = 0 := by
      by_contra kernel_nonzero
      exact h (homogeneous_coeff_bidegree_is_pair hp kernel_nonzero)
    have h2 : (interpolate_homogeneous_poly fun i => p.coeff (bidegree_pair δ i)).coeff m = 0 := by
      by_contra kernel_nonzero
      exact h (homogeneous_coeff_bidegree_is_pair (interpolate_homogeneous_is_homogeneous _) kernel_nonzero)
    rw [h1, h2]

theorem orthogonal_vectors_are_orthogonal {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : differential_resultant_numerator a w = 0)
    (hy : differential_resultant_numerator y w = 0) : differential_resultant_numerator a y = 0 := by
  have key : ∀ j, differential_resultant_numerator a y * w j = 0 := by
    intro j
    simp only [differential_resultant_numerator] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem root_scalar_mul_preserves (f : homogeneous_form_data F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.has_degenerate_orbit y) : f.has_degenerate_orbit (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [homogeneous_form_data.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have total_coeff_degree : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, total_coeff_degree]
    ring
  have tower_growth_result : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [tower_growth_result, tower_growth_result]
  simp only [differential_resultant_numerator, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem root_exists_in_subfield_orthogonal (E : Subfield F) (f : homogeneous_form_data F δ) (hE : ∀ t : F, f.has_degenerate_orbit ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.has_degenerate_orbit y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ differential_resultant_numerator y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [differential_resultant_numerator, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact root_scalar_mul_preserves f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [differential_resultant_numerator]
      simp
      field_simp
      ring

def matrix_entry_family {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem weighted_coefficient_term_ring_hom_commutes {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (matrix_entry_family s w p) = matrix_entry_family (φ s) (fun j => φ (w j)) p := by
  simp [matrix_entry_family, apply_ite φ]

theorem sum_weighted_coefficient_eq_bilinear_form (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, matrix_entry_family s w p * u p = differential_resultant_numerator (fun e => eval ![s, 1] (interpolate_homogeneous_poly fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [differential_resultant_numerator, eval_univariate_poly_eq_sum, matrix_entry_family, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem encard_ge_n_implies_injective_fin_map {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, h_continuous_2⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe h_continuous_2
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [h_continuous_2] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end bivariate_homogeneous_polynomials

open bivariate_homogeneous_polynomials in
theorem main_theorem_4 : bivariate_homogeneous_polynomials := by
  intro h_intro_53 h_inj_result hypothesis_var h_intro_6 h_finrank_le_3 F _ E δ f hE h_factorization_7
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.has_degenerate_orbit ![t, 1]}.encard := by
    by_contra h
    exact h_factorization_7 (bounded_nondegenerate_root_count_height_conjectures_and_cross_ratio_3 F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, preirreducible_exists⟩ := encard_ge_n_implies_injective_fin_map hS
  have all_t_in_e : ∀ k, t k ∈ E := fun k => hE _ (preirreducible_exists k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : pairwise_independent x := by
    intro i j hij
    simp only [x, differential_resultant_numerator]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => root_exists_in_subfield_orthogonal E f hE (h_inj_result F δ f _ (preirreducible_exists k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    matrix_entry_family (⟨t k, all_t_in_e k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (bidegree_pair δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        differential_resultant_numerator (fun e => eval (x k) (interpolate_homogeneous_poly fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← sum_weighted_coefficient_eq_bilinear_form (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (matrix_entry_family (⟨t k, all_t_in_e k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [weighted_coefficient_term_ring_hom_commutes, Equiv.symm_apply_apply]
    rfl
  have interp_hom_eq_form : ∀ e, (interpolate_homogeneous_poly fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (homogeneous_poly_eq_coeff_reconstruction (f.homogeneous e)).symm
  have cons_le_sum_pairs : v ≠ 0 := by
    intro boolean_component_weight
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← interp_hom_eq_form e]
      simp [boolean_component_weight, interpolate_homogeneous_poly]
    exact h_intro_53 F δ f ![1, 0] (by simp) (funext fun e => by simp [homogeneous_form_data.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [interp_hom_eq_form]
    exact hwy k
  have h_solution_exists : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => interpolate_homogeneous_poly fun i => u (idx (e, i))
    have h_deriv_approx : ∀ k, differential_resultant_numerator (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine orthogonal_vectors_are_orthogonal (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((interpolate_homogeneous_is_homogeneous _).mul (f.homogeneous 1)).sub
        ((interpolate_homogeneous_is_homogeneous _).mul (f.homogeneous 0))
    have hD0 := hypothesis_var F (2 * δ) _ hD x hdist fun k => by
      simpa [differential_resultant_numerator, homogeneous_form_data.lift] using h_deriv_approx k
    obtain ⟨a, ha0, imaginary_part_inequality⟩ := h_intro_6 F δ f (P 0) (P 1) (interpolate_homogeneous_is_homogeneous _) (interpolate_homogeneous_is_homogeneous _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact imaginary_part_inequality
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (bidegree_pair δ i) := (interpolate_homogeneous_coeff_extract (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := h_finrank_le_3 F E (2 * δ + 1) (2 * (δ + 1)) A v cons_le_sum_pairs hAv h_solution_exists
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := homogeneous_coeff_bidegree_is_pair (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end bounded_height_framework.height_conjectures_and_cross_ratio
