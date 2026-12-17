module
public import Proofs.squarefree_density_bound_3

@[expose] public section

namespace valuation_height_bounds_4

open Polynomial residue_field_derivations

private lemma power_free_two_implies_squarefree {a : ℤ} (ha : k_th_power_free 2 a) :
    Squarefree a.natAbs := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hdvd
  apply ha.2 x hx
  have : ((x * x : ℕ) : ℤ) ∣ a := Int.ofNat_dvd_left.mpr hdvd
  simpa [pow_two] using this

private lemma eq_of_square_product {a b : ℤ} (ha : k_th_power_free 2 a)
    (hb : k_th_power_free 2 b) (hab : IsSquare (a * b)) : a = b := by
  obtain ⟨r, hr⟩ := hab
  have ha0 : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha.1
  have corollary_Q : b.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb.1
  have hr0 : r.natAbs ≠ 0 := by
    intro h
    rw [Int.natAbs_eq_zero.mp h, mul_zero] at hr
    exact mul_ne_zero ha.1 hb.1 hr
  have logHeight_nat_bound : a.natAbs * b.natAbs = r.natAbs * r.natAbs := by
    rw [← Int.natAbs_mul, ← Int.natAbs_mul, hr]
  have hsa := power_free_two_implies_squarefree ha
  have quadratic_form_bound_by_rank := power_free_two_implies_squarefree hb
  have habs : a.natAbs = b.natAbs := by
    apply Nat.eq_of_factorization_eq ha0 corollary_Q
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) logHeight_nat_bound
    simp only [Nat.factorization_mul ha0 corollary_Q, Nat.factorization_mul hr0 hr0,
      Finsupp.add_apply] at h
    have h1 := hsa.natFactorization_le_one p
    have h2 := quadratic_form_bound_by_rank.natFactorization_le_one p
    omega
  rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
  · exact h
  · exfalso
    have house_nonneg_house_function_and_theta_polynomials : 0 ≤ a * b := hr ▸ mul_self_nonneg r
    have hpos : 0 < b * b := mul_self_pos.mpr hb.1
    rw [h] at house_nonneg_house_function_and_theta_polynomials
    linarith [neg_mul b b]

private lemma fiber_card_bound_polynomial {f : ℤ[X]} (total_coeff_degree : 1 ≤ f.natDegree)
    (A : Finset ℕ) (v : ℤ) :
    (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card ≤ f.natDegree := by
  classical
  have kernel_nonzero : f - C v ≠ 0 := by
    intro h
    have : (f - C v).natDegree = f.natDegree := natDegree_sub_C
    rw [h, natDegree_zero] at this
    omega
  calc (A.filter fun m : ℕ => f.eval (m : ℤ) = v).card
      = ((A.filter fun m : ℕ => f.eval (m : ℤ) = v).image (fun m : ℕ => (m : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ (f - C v).roots.toFinset.card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
        have alg_hom_result := (Finset.mem_filter.mp hm).2
        rw [Multiset.mem_toFinset, mem_roots kernel_nonzero, IsRoot.def, eval_sub, eval_C, alg_hom_result, sub_self]
    _ ≤ (f - C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f - C v).natDegree := card_roots' _
    _ = f.natDegree := natDegree_sub_C

private lemma card_bound_via_min_fibers {T : Finset ℕ} {g : ℕ → ℤ} {D : ℕ}
    (last_component_2 : ∀ v : ℤ, (T.filter fun m => g m = v).card ≤ D) :
    T.card ≤ D * (T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m).card := by
  classical
  set s := T.filter fun n => ∀ m ∈ T, g m = g n → n ≤ m
  have hsub : T ⊆ s.biUnion fun n => T.filter fun m => g m = g n := by
    intro m hm
    set F := T.filter fun k => g k = g m
    have hF : F.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
    have hk := Finset.min'_mem F hF
    have h_length_bound_5 := (Finset.mem_filter.mp hk).1
    have h_k_le_g := (Finset.mem_filter.mp hk).2
    refine Finset.mem_biUnion.mpr ⟨F.min' hF, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨h_length_bound_5, fun m' hm' hg => ?_⟩
      exact Finset.min'_le F m' (Finset.mem_filter.mpr ⟨hm', hg.trans h_k_le_g⟩)
    · exact Finset.mem_filter.mpr ⟨hm, h_k_le_g.symm⟩
  calc T.card ≤ (s.biUnion fun n => T.filter fun m => g m = g n).card :=
        Finset.card_le_card hsub
    _ ≤ s.card * D := Finset.card_biUnion_le_card_mul _ _ _ fun n _ => last_component_2 (g n)
    _ = D * s.card := Nat.mul_comm _ _

open scoped Classical in
theorem main_result_density_implies_nonsquare : density_implies_nonsquare := by
  intro N₀ D hL f hsep total_coeff_degree H hH hfix N hN₀
  set T := (Finset.Icc 1 N).filter fun n : ℕ => k_th_power_free 2 (f.eval (n : ℤ))
  set s : Finset ℕ :=
    T.filter fun n : ℕ => ∀ m : ℕ, m ∈ T → f.eval (m : ℤ) = f.eval (n : ℤ) → n ≤ m
  have h_mul_le_13 : s ⊆ T := Finset.filter_subset _ _
  have h_mem_t_4 : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have h_generic : ∀ n : ℕ, n ∈ s → k_th_power_free 2 (f.eval (n : ℤ)) := fun n hn =>
    (Finset.mem_filter.mp (h_mul_le_13 hn)).2
  have hcard : T.card ≤ f.natDegree * s.card :=
    card_bound_via_min_fibers fun v => fiber_card_bound_polynomial total_coeff_degree T v
  refine ⟨s, h_mul_le_13.trans h_mem_t_4, ?_, fun n hn => (h_generic n hn).1, ?_⟩
  · have hd : (0 : ℝ) < f.natDegree := by exact_mod_cast total_coeff_degree
    have h1 : (N : ℝ) / D f.natDegree H ≤ T.card := hL f hsep H hH hfix N hN₀
    have h2 : (T.card : ℝ) ≤ f.natDegree * s.card := by exact_mod_cast hcard
    change ((N : ℝ) / ((f.natDegree * D f.natDegree H : ℕ) : ℝ)) ≤ s.card
    rw [Nat.cast_mul, mul_comm, ← div_div, div_le_iff₀ hd]
    linarith
  · intro m hm n hn hmn hsq
    have heq := eq_of_square_product (h_generic m hm) (h_generic n hn) hsq
    have exists_orthogonal_nilpotent_element := (Finset.mem_filter.mp hm).2
    have h_mem_filter_5 := (Finset.mem_filter.mp hn).2
    exact hmn (le_antisymm (exists_orthogonal_nilpotent_element n (h_mul_le_13 hn) heq.symm) (h_mem_filter_5 m (h_mul_le_13 hm) heq))

end valuation_height_bounds_4
