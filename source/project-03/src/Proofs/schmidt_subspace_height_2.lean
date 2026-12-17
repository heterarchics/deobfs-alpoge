module
public import Proofs.schmidt_subspace_height
public import Proofs.height_deletion_bounds
public import Proofs.height_basic_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K]

private theorem sup_monotone_under_injection (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem monotone_under_composition {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : height_with_unity_prepended (α ∘ f) ≤ height_with_unity_prepended α :=
  height_comparison_all_places _ _ (fun w => sup_monotone_under_injection (fun y => w y) α f)
    (fun v => sup_monotone_under_injection (fun y => v y) α f)

private theorem nonneg_height_and_lattice_definitions_6 {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ combined_height e α P :=
  add_nonneg (nonneg_quantity α) (Finset.sum_nonneg fun i _ => nonneg_quantity _)

private theorem monotone_under_injective_reindexing {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : combined_height e (α ∘ f) (P ∘ f) ≤ combined_height e α P := by
  classical
  unfold combined_height
  have h1 := monotone_under_composition α f
  have h2 : ∑ j, height_with_unity_prepended (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j) := by
    have hasFDeriv_im_of_hasDerivAt := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => height_with_unity_prepended (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at hasFDeriv_im_of_hasDerivAt ⊢
    rw [← hasFDeriv_im_of_hasDerivAt]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => nonneg_quantity _)
  linarith

private theorem nonvanishing_linear_combination_height_and_lattice_definitions {R : ℕ → ℕ → ℕ → ℕ} (hR : vanishing_bound_uniform R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : multiplicative_independence_height_and_lattice_definitions α)
    (total_coeff_degree : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((sup_range_function R n e d : ℝ) + 1) * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (kernel_nonzero : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : multiplicative_independence_height_and_lattice_definitions (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => total_coeff_degree _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using kernel_nonzero _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + combined_height e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have quadratic_fourier_bound : (R r e d : ℝ) ≤ sup_range_function R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := monotone_under_injective_reindexing e α P hg
  have h_alg_indep_apply := nonneg_height_and_lattice_definitions_6 e (α ∘ g) (P ∘ g)
  have hD := log_discriminant_nonneg_height_bound_system (K := K)
  have h1 : (R r e d : ℝ) * (1 + combined_height e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      sup_range_function R n e d * (1 + combined_height e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul quadratic_fourier_bound (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem schmidt_subspace_main_result : schmidt_subspace_main_property := by
  classical
  intro R hR K _ _ n e d hd α P hα total_coeff_degree k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have kernel_nonzero : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, weighted_polynomial_evaluation α P ι k l ≠ 0 := by
    intro J left_kernel_of_one_minus_eps
    have h := nonvanishing_linear_combination_height_and_lattice_definitions hR hd α P hα total_coeff_degree hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => kernel_nonzero _)
      (Finset.card_pos.2 left_kernel_of_one_minus_eps)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, weighted_polynomial_evaluation α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, weighted_polynomial_evaluation α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have h_max_image_5 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, h_max_image_5⟩
  have hu : ∑ l, weighted_polynomial_evaluation α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, kernel_nonzero, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (kernel_nonzero l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := weighted_polynomial_evaluation α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI smul_is_unit_submodule
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with left_kernel_of_one_minus_eps
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, left_kernel_of_one_minus_eps, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact smul_is_unit_submodule (Finset.eq_univ_of_forall h)
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [left_kernel_of_one_minus_eps, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi
    exact hsub J ⟨l, by simp [left_kernel_of_one_minus_eps, hi]⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
