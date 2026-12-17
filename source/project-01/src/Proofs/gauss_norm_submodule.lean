import Proofs.witt_vector_filtration_3
import Proofs.witt_vector_coefficients_3

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

namespace gauss_norm_submodule

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem set_monotone_in_radius_gauss_norm_submodule {r r' : ℝ} (h : r ≤ r') : witt_filter_submodule p K n w r ≤ witt_filter_submodule p K n w r' :=
  Submodule.map_mono fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

theorem identity_in_set_at_zero : (1 : S) ∈ witt_filter_submodule p K n w 0 := by
  have h := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (Submodule.zero_mem (weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem level_set_mul {r r' : ℝ} {y z : S} (hy : y ∈ witt_filter_submodule p K n w r) (hz : z ∈ witt_filter_submodule p K n w r') :
    y * z ∈ witt_filter_submodule p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, norm_set_mul hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def poly_gauss_norm_submodule (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ witt_filter_submodule p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem poly_gauss_norm_monotone {r r' : ℝ} (h : r ≤ r') : poly_gauss_norm_submodule p K n w σ r ≤ poly_gauss_norm_submodule p K n w σ r' :=
  fun _ hg I => set_monotone_in_radius_gauss_norm_submodule h (hg I)

theorem poly_gauss_norm_one : (1 : MvPolynomial σ S) ∈ poly_gauss_norm_submodule p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact identity_in_set_at_zero
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem poly_gauss_norm_C {r : ℝ} {s : S} (hs : s ∈ witt_filter_submodule p K n w r) : (C s : MvPolynomial σ S) ∈ poly_gauss_norm_submodule p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem poly_gauss_norm_X (v : σ) : (X v : MvPolynomial σ S) ∈ poly_gauss_norm_submodule p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact identity_in_set_at_zero
  · exact Submodule.zero_mem _

theorem poly_gauss_norm_mul {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ poly_gauss_norm_submodule p K n w σ r)
    (hh : h ∈ poly_gauss_norm_submodule p K n w σ r') : g * h ∈ poly_gauss_norm_submodule p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => level_set_mul (hg x.1) (hh x.2)

theorem poly_gauss_norm_pow {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ poly_gauss_norm_submodule p K n w σ r) (k : ℕ) :
    g ^ k ∈ poly_gauss_norm_submodule p K n w σ (k * r) := by
  induction k with
  | zero => simpa using poly_gauss_norm_one
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact poly_gauss_norm_mul ih hg

theorem poly_gauss_norm_finprod {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ poly_gauss_norm_submodule p K n w σ (r i)) : ∏ i ∈ s, g i ∈ poly_gauss_norm_submodule p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using poly_gauss_norm_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact poly_gauss_norm_mul (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem poly_gauss_norm_aeval {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S) (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D) (hf : ∀ v ∈ F.vars, f v ∈ poly_gauss_norm_submodule p K n w σ (wt v * t)) :
    aeval f F ∈ poly_gauss_norm_submodule p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have H_product_rule := poly_gauss_norm_finprod a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => poly_gauss_norm_pow (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine poly_gauss_norm_monotone (le_of_eq ?_) H_product_rule
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def step_finite_decomposition (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ poly_gauss_norm_submodule p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem step_finite_decomposition.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : step_finite_decomposition p K n w σ N c t A)
    (hB : step_finite_decomposition p K n w σ N c t B) : step_finite_decomposition p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine poly_gauss_norm_aeval _ _ _ t (bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc.wittAdd_isWeightedHomogeneous p c j) ?_
  rintro ⟨b, i⟩ ratio_le_sum_cross
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittAdd_vars p j ratio_le_sum_cross)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function] using hA i hi
  · simpa [bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function] using hB i hi

theorem step_finite_decomposition.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)} (hA : step_finite_decomposition p K n w σ N c t A)
    (hB : step_finite_decomposition p K n w σ N 0 t B) : step_finite_decomposition p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc.wittMul_isWeightedHomogeneous p c 0 j
  rw [add_zero] at h
  refine poly_gauss_norm_aeval _ _ _ t h ?_
  rintro ⟨b, i⟩ ratio_le_sum_cross
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_product.1 (WittVector.wittMul_vars p j ratio_le_sum_cross)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function] using hA i hi
  · simpa [bounded_height_framework_2.height_bound_implications.uniform_filtration_lift_structure.Loc.two_weight_function] using hB i hi

theorem step_finite_decomposition.G_sum {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι) (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, step_finite_decomposition p K n w σ N c t (A i)) : step_finite_decomposition p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end gauss_norm_submodule

open gauss_norm_submodule in
theorem main_result_57 : gauss_norm_submodule := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : ∀ (a : WittVector p S) (c' : ℕ), derivation_in_unit_ball p K (m + 1) w c' a →
      step_finite_decomposition p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact poly_gauss_norm_C (ha j hj)
  have huni : ∀ k, step_finite_decomposition p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) (m + 1) 0 t (teichm_ller_lift p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [teichm_ller_lift, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using poly_gauss_norm_X (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, step_finite_decomposition p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * teichm_ller_lift p (fun _ : κ => m + 1) S k) := fun l =>
    (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ _ (hx l)).add (step_finite_decomposition.G_sum _ _ fun k _ => (map_commutes_homogeneous_component_linear_forms_and_integrality_conditions _ _ (hν l k)).mul (huni k))
  suffices h : edge_point p m x ν Q ∈ poly_gauss_norm_submodule p K (m + 1) w (tree_node_tree_pullback_submodule fun _ : κ => m + 1) ((c * d : ℕ) : ℝ) from h I
  unfold edge_point ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have H_product_rule := poly_gauss_norm_finprod a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => poly_gauss_norm_pow (hX v.1.1 v.1.2 v.2) (a v)
  refine poly_gauss_norm_monotone ?_ H_product_rule
  have total_coeff_degree := mem_closed_sublevel_iff.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * degree_2 p 1 a := by
        rw [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [adjugate_times_eval, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left total_coeff_degree (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end bounded_height_framework_2.witt_vector_valuation_filtration
