module
public import Proofs.bounded_height_diophantine

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem normalized_height_equals_log_height_over_degree {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    degree_weight_finsupp x = Height.logHeight x / (Module.finrank ℚ K : ℝ) := by
  rw [degree_weight_finsupp, height_product_height_and_lattice_definitions, Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hx]
  rfl

private theorem height_cons_one_formula {n : ℕ} (l : Fin n → K) :
    height_with_unity_prepended l = Height.logHeight (Fin.cons 1 l : Fin (n + 1) → K) / (Module.finrank ℚ K : ℝ) :=
  normalized_height_equals_log_height_over_degree _ fun h => one_ne_zero (congrFun h 0)

private theorem nonneg_quantity {n : ℕ} (l : Fin n → K) : 0 ≤ height_with_unity_prepended l := by
  rw [height_cons_one_formula]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem height_singleton_formula (t : K) :
    height_with_unity_prepended ![t] = Height.logHeight₁ t / (Module.finrank ℚ K : ℝ) := by
  have h : (Fin.cons 1 ![t] : Fin 2 → K) = ![1, t] := rfl
  rw [height_cons_one_formula, h, Height.logHeight_swap, ← Height.logHeight₁_eq_logHeight]

private theorem height_component_le_total {m : ℕ} (x : Fin m → K) (i : Fin m) :
    height_with_unity_prepended ![x i] ≤ height_with_unity_prepended x := by
  rw [height_cons_one_formula, height_cons_one_formula]
  have h : (Fin.cons 1 ![x i] : Fin 2 → K) =
      (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![0, i.succ] := by
    funext p
    fin_cases p <;> rfl
  rw [h]
  gcongr
  exact Height.logHeight_comp_le _ _

private theorem height_le_sum_components {m : ℕ} (t : Fin m → K) : height_with_unity_prepended t ≤ ∑ i, height_with_unity_prepended ![t i] := by
  simp only [height_cons_one_formula]
  rw [← Finset.sum_div]
  gcongr
  let y : Fin m → Fin 2 → K := fun i => ![1, t i]
  have hy : ∀ i, y i ≠ 0 := fun i h => one_ne_zero (congrFun h 0)
  have key := Height.logHeight_fun_prod_eq hy
  let g : Fin (m + 1) → Fin m → Fin 2 :=
    Fin.cons (fun _ => 0) fun i k => if k = i then 1 else 0
  have hcomp : (Fin.cons 1 t : Fin (m + 1) → K) =
      (fun I : Fin m → Fin 2 => ∏ a, y a (I a)) ∘ g := by
    funext p
    refine Fin.cases ?_ (fun i => ?_) p
    · simp [g, y]
    · simp only [Function.comp_apply, g, Fin.cons_succ]
      rw [Finset.prod_eq_single i (fun k _ hk => by simp [y, hk]) (by simp)]
      simp [y]
  have hsum : ∑ i, Height.logHeight (Fin.cons 1 ![t i] : Fin 2 → K) =
      ∑ a, Height.logHeight (y a) := rfl
  rw [hsum, ← key, hcomp]
  exact Height.logHeight_comp_le _ _

private theorem log_discriminant_nonneg_height_bound_system : 0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem log_product_norms_nonneg (T : Finset (FinitePlace K)) : 0 ≤ Real.log (product_abs_norms_finite_places T) := by
  unfold product_abs_norms_finite_places
  rw [← Nat.cast_prod]
  exact Real.log_natCast_nonneg _

theorem subspace_bound_implies_unit_height_bound (A : ℕ → ℕ → ℕ) : prop_implication_of_conditions A := by
  intro hA K _ _ d hd T r a x I j₀ sieve_bound hx₀ hunit exists_orthogonal_nilpotent_element j hj
  obtain ⟨-, kernel_nonzero, hsum, hsub⟩ := exists_orthogonal_nilpotent_element
  have ha₀ : a j₀ ≠ 0 := left_ne_zero_of_mul (kernel_nonzero j₀ sieve_bound)
  have complexification_tensor_lift : 0 ≤ Real.log |(discr K : ℝ)| := log_discriminant_nonneg_height_bound_system
  have hL2 : 0 ≤ Real.log (product_abs_norms_finite_places T) := log_product_norms_nonneg T
  have hS : 0 ≤ ∑ j' ∈ I, height_with_unity_prepended ![a j' / a j₀] :=
    Finset.sum_nonneg fun _ _ => nonneg_quantity _
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ (A (I.card - 1) d : ℝ) := Nat.cast_nonneg _
  by_cases j_eq_j_prime : j = j₀
  · subst j_eq_j_prime
    rw [hx₀, height_singleton_formula, Height.logHeight₁_one, zero_div]
    exact mul_nonneg h_poly_coeff_nonneg (by linarith)
  have hjm : j ∈ I.erase j₀ := Finset.mem_erase.2 ⟨j_eq_j_prime, hj⟩
  set m := I.card - 1
  have preservation : (I.erase j₀).card = m := Finset.card_erase_of_mem sieve_bound
  let e : Fin m ≃ ↥(I.erase j₀) := ((I.erase j₀).equivFinOfCardEq preservation).symm
  have hasFDeriv_re_of_hasDerivAt : ∀ {M : Type} [AddCommMonoid M] (g : Fin r → M),
      ∑ i, g (e i) = ∑ j ∈ I.erase j₀, g j := fun g => by
    rw [← Finset.sum_coe_sort (I.erase j₀)]
    exact e.sum_comp (fun j => g j)
  let a' : Fin m → K := fun i => -(a (e i) / a j₀)
  let x' : Fin m → K := fun i => x (e i)
  have coeff_zero_nonzero : ∀ i, unit_outside_finite_places T (x' i) :=
    fun i => hunit _ (Finset.mem_of_mem_erase (e i).2)
  have h_erase_decomp : ∑ j ∈ I.erase j₀, a j * x j = -a j₀ := by
    have h := Finset.add_sum_erase I (fun j => a j * x j) sieve_bound
    rw [hsum, hx₀, mul_one] at h
    linear_combination h
  have heq : ∑ i, a' i * x' i = 1 := by
    calc ∑ i, a' i * x' i = ∑ j ∈ I.erase j₀, -(a j / a j₀) * x j :=
          hasFDeriv_re_of_hasDerivAt fun j => -(a j / a j₀) * x j
      _ = -(∑ j ∈ I.erase j₀, a j * x j) / a j₀ := by
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 1 := by rw [h_erase_decomp, neg_neg, div_self ha₀]
  have norm_sq_le_bound : ∀ J : Finset (Fin m), J.Nonempty → ∑ i ∈ J, a' i * x' i ≠ 0 := by
    intro J left_kernel_of_one_minus_eps
    let f : Fin m ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
    have union_subset_2 : J.map f ⊆ I.erase j₀ := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
      exact (e i).2
    have hne' := hsub _ (union_subset_2.trans_ssubset (Finset.erase_ssubset sieve_bound)) (left_kernel_of_one_minus_eps.map)
    rw [Finset.sum_map] at hne'
    have h : ∑ i ∈ J, a' i * x' i = -(∑ i ∈ J, a (f i) * x (f i)) / a j₀ := by
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [a', x', f]; simp; ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.2 hne') ha₀
  have hB := hA m d K hd T a' x' coeff_zero_nonzero heq norm_sq_le_bound
  have ha' : height_with_unity_prepended a' ≤ ∑ j' ∈ I, height_with_unity_prepended ![a j' / a j₀] := by
    calc height_with_unity_prepended a' ≤ ∑ i, height_with_unity_prepended ![a' i] := height_le_sum_components a'
      _ = ∑ i, height_with_unity_prepended ![a (e i) / a j₀] := Finset.sum_congr rfl fun i _ => by
          simp only [a', height_singleton_formula, Height.logHeight₁_neg]
      _ = ∑ j ∈ I.erase j₀, height_with_unity_prepended ![a j / a j₀] := hasFDeriv_re_of_hasDerivAt fun j => height_with_unity_prepended ![a j / a j₀]
      _ ≤ ∑ j' ∈ I, height_with_unity_prepended ![a j' / a j₀] :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ => nonneg_quantity _
  have hxj : x' (e.symm ⟨j, hjm⟩) = x j := by simp [x']
  calc height_with_unity_prepended ![x j] ≤ height_with_unity_prepended x' := hxj ▸ height_component_le_total x' (e.symm ⟨j, hjm⟩)
    _ ≤ (A m d : ℝ) * (1 + height_with_unity_prepended a' + Real.log |(discr K : ℝ)| + Real.log (product_abs_norms_finite_places T)) := hB
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_poly_coeff_nonneg

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
