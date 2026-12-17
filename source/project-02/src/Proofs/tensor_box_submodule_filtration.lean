import Proofs.tensor_valuation_kernel
import Proofs.valuation_reduction_map_2

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem pure_tensor_in_box_submodule {U : Submodule k V} {U' : Submodule k V'} {u : V} {q : V'} (hu : u ∈ U) (hq : q ∈ U') :
    u ⊗ₜ[k] q ∈ box U U' := Submodule.apply_mem_map₂ (TensorProduct.mk k V V') hu hq

theorem box_submodule_induction {U : Submodule k V} {U' : Submodule k V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ U, ∀ q ∈ U', p (u ⊗ₜ[k] q)) (add : ∀ s t, p s → p t → p (s + t)) {s : V ⊗[k] V'}
    (hs : s ∈ box U U') : p s := by
  refine Submodule.iSup_induction _ (motive := p) hs ?_ ?_ add
  · rintro u _ ⟨q, hq, rfl⟩
    exact tmul u u.2 q hq
  · simpa using tmul 0 U.zero_mem 0 U'.zero_mem

theorem join_monotone {U W : Submodule k V} {U' W' : Submodule k V'} (h : U ≤ W) (h' : U' ≤ W') : box U U' ≤ box W W' :=
  Submodule.map₂_le_map₂ h h'

theorem tensor_product_in_full_box (s : V ⊗[k] V') : s ∈ box (⊤ : Submodule k V) (⊤ : Submodule k V') := by
  induction s using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul u q => exact pure_tensor_in_box_submodule trivial trivial
  | add s t hs ht => exact Submodule.add_mem _ hs ht

theorem pure_tensor_in_span_box {A : Set V} {A' : Set V'} {u : V} {q : V'} (hu : u ∈ A) (hq : q ∈ A') :
    u ⊗ₜ[k] q ∈ tensor_add_subgroup_closure k A A' := AddSubgroup.subset_closure ⟨u, hu, q, hq, rfl⟩

theorem span_box_induction {A : Set V} {A' : Set V'} {p : V ⊗[k] V' → Prop}
    (tmul : ∀ u ∈ A, ∀ q ∈ A', p (u ⊗ₜ[k] q)) (zero : p 0) (add : ∀ s t, p s → p t → p (s + t))
    (neg : ∀ s, p s → p (-s)) {s : V ⊗[k] V'} (hs : s ∈ tensor_add_subgroup_closure k A A') : p s := by
  induction hs using AddSubgroup.closure_induction with
  | mem _ h => obtain ⟨u, hu, q, hq, rfl⟩ := h; exact tmul u hu q hq
  | zero => exact zero
  | add s t _ _ hs ht => exact add s t hs ht
  | neg s _ hs => exact neg s hs

theorem span_box_monotone {A B : Set V} {A' B' : Set V'} (h : A ⊆ B) (h' : A' ⊆ B') : tensor_add_subgroup_closure k A A' ≤ tensor_add_subgroup_closure k B B' :=
  AddSubgroup.closure_mono (Set.image2_subset h h')

variable {b : Valuation k ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}

theorem filtration_zero_map_is_zero (h : orthogonal_basis b ν e) : ν 0 = 0 := by
  have := h 0
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at this
  rw [this]
  exact le_antisymm (Finset.sup_le fun _ _ => le_rfl) zero_le

theorem valuation_scaled_basis_eq_bound (h : orthogonal_basis b ν e) (c : k) (l : Fin r) : ν (c • e l) = b c := by
  classical
  have := h (Pi.single l c)
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same] at this
  rw [this]
  refine le_antisymm (Finset.sup_le fun m _ => ?_) ?_
  · by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  · simpa using Finset.le_sup (f := fun m => b ((Pi.single l c : Fin r → k) m)) (Finset.mem_univ l)

theorem valuation_basis_eq_one (h : orthogonal_basis b ν e) (l : Fin r) : ν (e l) = 1 := by simpa using valuation_scaled_basis_eq_bound h 1 l

theorem orthonormal_basis_norm_bound (h : orthogonal_basis b ν e) (a : Fin r → k) (l : Fin r) : b (a l) ≤ ν (∑ m, a m • e m) := by
  rw [h a]
  exact Finset.le_sup (f := fun m => b (a m)) (Finset.mem_univ l)

theorem basis_linear_independent_lattice_reduction_valuation_main_results (h : orthogonal_basis b ν e) : LinearIndependent k e := by
  rw [Fintype.linearIndependent_iff]
  intro a ha l
  have := orthonormal_basis_norm_bound h a l
  rw [ha, filtration_zero_map_is_zero h] at this
  simpa using this

end Linear

theorem log_mul_nonneg {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) : neg_log (x * y) = neg_log x + neg_log y := by
  unfold neg_log
  rw [NNReal.coe_mul, Real.log_mul (by simpa using hx) (by simpa using hy)]
  ring

theorem log_pow_nonneg (x : ℝ≥0) (n : ℕ) : neg_log (x ^ n) = n * neg_log x := by
  unfold neg_log
  rw [NNReal.coe_pow, Real.log_pow]
  ring

theorem is_antitone_norm_and_height_monotonicity {x y : ℝ≥0} (hx : x ≠ 0) (h : x ≤ y) : neg_log y ≤ neg_log x :=
  neg_le_neg (Real.log_le_log (by simpa using pos_iff_ne_zero.2 hx) (by exact_mod_cast h))

theorem valuation_one_eq_zero_reduced_basis_valuation : neg_log 1 = 0 := by simp [neg_log]

theorem log_nonneg_le_one {x : ℝ≥0} (h : x ≤ 1) : 0 ≤ neg_log x :=
  neg_nonneg.2 (Real.log_nonpos x.2 (by exact_mod_cast h))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem iterated_derivation_tmul (D : Derivation k F F) (i : ℕ) (u q : F) : iterated_derivation_tensor_map D i (u ⊗ₜ[k] q) = u * D^[i] q := by
  simp [iterated_derivation_tensor_map, Module.End.pow_apply]

theorem iterated_derivation_smul_lattice_reduction_valuation_main_results (D : Derivation k F F) (i : ℕ) (f : F) (s : F ⊗[k] F) : iterated_derivation_tensor_map D i (f • s) = f * iterated_derivation_tensor_map D i s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => rw [smul_tmul', iterated_derivation_tmul, iterated_derivation_tmul, smul_eq_mul, mul_assoc]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]

theorem mem_ker_iterated_derivations_iff {D : Derivation k F F} {i : ℕ} {s : F ⊗[k] F} : s ∈ kernel_intersection_below_degree D i ↔ ∀ j < i, iterated_derivation_tensor_map D j s = 0 := by
  simp [kernel_intersection_below_degree, Submodule.mem_iInf]

theorem valuation_ge_zero_of_zero_poly (D : Derivation k F F) : kernel_intersection_below_degree D 0 = ⊤ := by
  ext s
  simp [mem_ker_iterated_derivations_iff]

theorem iterated_derivation_succ_kernel (D : Derivation k F F) (i : ℕ) : kernel_intersection_below_degree D (i + 1) = kernel_intersection_below_degree D i ⊓ LinearMap.ker (iterated_derivation_tensor_map D i) := by
  ext s
  simp only [mem_ker_iterated_derivations_iff, Submodule.mem_inf, LinearMap.mem_ker, Nat.lt_succ_iff_lt_or_eq]
  exact ⟨fun h => ⟨fun j hj => h j (Or.inl hj), h i (Or.inr rfl)⟩,
    fun h j hj => hj.elim (h.1 j) fun e => e ▸ h.2⟩

theorem iterated_derivation_kernel_antitone (D : Derivation k F F) {i j : ℕ} (h : i ≤ j) : kernel_intersection_below_degree D j ≤ kernel_intersection_below_degree D i :=
  fun _ hs => mem_ker_iterated_derivations_iff.2 fun m hm => mem_ker_iterated_derivations_iff.1 hs m (hm.trans_le h)

theorem iterated_derivation_kernel_smul_mem {D : Derivation k F F} {i : ℕ} (f : F) {s : F ⊗[k] F} (hs : s ∈ kernel_intersection_below_degree D i) : f • s ∈ kernel_intersection_below_degree D i :=
  mem_ker_iterated_derivations_iff.2 fun j hj => by rw [iterated_derivation_smul_lattice_reduction_valuation_main_results, mem_ker_iterated_derivations_iff.1 hs j hj, mul_zero]

theorem smul_tmul_one (f : F) (s : F ⊗[k] F) : f • s = f ⊗ₜ[k] (1 : F) * s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul u q => simp [smul_tmul']
  | add s t hs ht => rw [smul_add, mul_add, hs, ht]

theorem mul_tmul_mem_box {U U' W W' : Submodule k F} {u u' : F} (h : ∀ f ∈ U, u * f ∈ W) (h' : ∀ f ∈ U', u' * f ∈ W')
    {s : F ⊗[k] F} (hs : s ∈ box U U') : u ⊗ₜ[k] u' * s ∈ box W W' := by
  refine box_submodule_induction (p := fun s => u ⊗ₜ[k] u' * s ∈ box W W') (fun f hf q hq => ?_) (fun s t hs ht => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact pure_tensor_in_box_submodule (h f hf) (h' q hq)
  · rw [mul_add]
    exact Submodule.add_mem _ hs ht

theorem smul_tmul_mem_box_left {U U' W : Submodule k F} {u : F} (h : ∀ f ∈ U, u * f ∈ W) {s : F ⊗[k] F} (hs : s ∈ box U U') :
    u • s ∈ box W U' := by
  rw [smul_tmul_one]
  exact mul_tmul_mem_box h (fun f hf => by simpa using hf) hs

theorem mul_tmul_mem_box_set {A A' B B' : Set F} {u u' : F} (h : ∀ f ∈ A, u * f ∈ B) (h' : ∀ f ∈ A', u' * f ∈ B')
    {s : F ⊗[k] F} (hs : s ∈ tensor_add_subgroup_closure k A A') : u ⊗ₜ[k] u' * s ∈ tensor_add_subgroup_closure k B B' := by
  refine span_box_induction (p := fun s => u ⊗ₜ[k] u' * s ∈ tensor_add_subgroup_closure k B B') (fun f hf q hq => ?_) ?_ (fun s t hs ht => ?_)
    (fun s hs => ?_) hs
  · rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact pure_tensor_in_span_box (h f hf) (h' q hq)
  · simp
  · rw [mul_add]
    exact AddSubgroup.add_mem _ hs ht
  · rw [mul_neg]
    exact AddSubgroup.neg_mem _ hs

theorem add_is_additive (E E' : divisor_data k F) : (E + E').degree_2 = E.degree_2 + E'.degree_2 :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) (n : ℤ) : divisor_data.degree_2 (Finsupp.single P n) = n := Finsupp.sum_single_index rfl

noncomputable def degree_add_monoid_hom : divisor_data k F →+ ℤ := AddMonoidHom.mk' divisor_data.degree_2 add_is_additive

theorem zero_is_zero_graded_ideal_witt_constructions : divisor_data.degree_2 (0 : divisor_data k F) = 0 := map_zero (degree_add_monoid_hom (k := k) (F := F))

theorem valuation_neg_reduced_basis_valuation (E : divisor_data k F) : (-E).degree_2 = -E.degree_2 := map_neg degree_add_monoid_hom E

theorem degree_sub (E E' : divisor_data k F) : (E - E').degree_2 = E.degree_2 - E'.degree_2 := map_sub degree_add_monoid_hom E E'

theorem degree_smul (n : ℤ) (E : divisor_data k F) : (n • E).degree_2 = n * E.degree_2 := map_zsmul degree_add_monoid_hom n E

theorem eq_of_radius_eq {P P' : valuation_subring_data_reduced_basis_valuation k F} (h : P.R = P'.R) : P = P' := by
  cases P
  cases P'
  congr

theorem derivation_restrict_scalars_zero (D : Derivation k F F) : good_element_condition_growth_sequence_moments (0 : Derivation ℤ k k) (D.restrictScalars ℤ) := fun c => by
  simp

namespace extension_frame_data
variable {X : Frame k F} (Q : extension_frame_data X)

theorem iota_tmul_eq (u q : F) : Q.ι (u ⊗ₜ[k] q) = algebraMap Q.Φ Q.G (Q.i u) * Q.j q := rfl

theorem iota_smul (f : F) (s : F ⊗[k] F) : Q.ι (f • s) = Q.i f • Q.ι s := by
  rw [smul_tmul_one, map_mul, iota_tmul_eq, map_one, mul_one, Algebra.smul_def]

end extension_frame_data

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
