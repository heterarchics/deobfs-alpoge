module
public import Proofs.derivation_coefficient_map_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.derivation_lie_algebra_galois
open Module

variable {E L : Type} [Field E] [Field L] [Algebra E L] {g : ℕ} (w : Derivation E L L →ₗ[L] (Fin g → L))

theorem derivation_image_swap (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u : Derivation E L L} (hs : ∃ s : Derivation E L L, (fun i => D (w u i)) = w s) :
    ∃ s : Derivation E L L, (fun i => u (w D i)) = w s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun i => ?_⟩
  have h1 := hC D u i
  have h2 : D (w u i) = w s i := congrFun hs i
  rw [map_sub, Pi.sub_apply, ← h1, ← h2]
  ring

theorem iff_image_closed (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D : Derivation E L L} :
    determinant_height_bound (⇑w) D ↔ ∀ t : Derivation E L L, ∃ s : Derivation E L L, (fun i => t (w D i)) = w s :=
  ⟨fun hD t => derivation_image_swap w hC (hD t), fun hD u => derivation_image_swap w hC (hD u)⟩

theorem derivation_map_annihilator_closed (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u s : Derivation E L L} (hD : determinant_height_bound (⇑w) D) (hu : determinant_height_bound (⇑w) u)
    (hs : (fun i => D (w u i)) = w s) : determinant_height_bound (⇑w) s := by
  rw [iff_image_closed w hC] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨main_theorem_chain_2_main_implication_chains, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + main_theorem_chain_2_main_implication_chains, funext fun i => ?_⟩
  have e1 : t (w u i) = w s1 i := congrFun h1 i
  have e2 : D (w s1 i) = w s2 i := congrFun h2 i
  have eval_rename_sum_inr_eq_aeval_map : ⁅t, D⁆ (w u i) = w main_theorem_chain_2_main_implication_chains i := congrFun h3 i
  have e_image_finset : D (w u i) = w s i := congrFun hs i
  rw [map_add, Pi.add_apply, ← e_image_finset, ← e2, ← e1, ← eval_rename_sum_inr_eq_aeval_map, Derivation.commutator_apply]
  ring

def submodule_2 : Submodule L (Derivation E L L) where
  carrier := {D | determinant_height_bound (⇑w) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun i => by simp [← congrFun hs i, ← congrFun hs' i]⟩
  zero_mem' u := ⟨0, funext fun i => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun i => by simp [← congrFun hs i]⟩

theorem galois_descendant_lie_algebra_condition [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (cone_hypothesis : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0)
    (C : IntermediateField E L) (hN : ∀ D : Derivation E L L, determinant_height_bound (⇑w) D ↔ ∀ f ∈ C, D f = 0)
    (weight_bound_2 : ∀ f, (∀ D : Derivation E L L, determinant_height_bound (⇑w) D → D f = 0) → f ∈ C) :
    derivation_image_spanned_by_finite_data (⇑w) (determinant_height_bound (⇑w)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (Fin g → L), W = (submodule_2 w).map w := ⟨_, rfl⟩
  have h_mem_iff_3 : ∀ x, x ∈ W ↔ ∃ D : Derivation E L L, determinant_height_bound (⇑w) D ∧ w D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E L L, determinant_height_bound (⇑w) D → ∀ x ∈ W, (fun i => D (x i)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (h_mem_iff_3 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (h_mem_iff_3 _).2 ⟨s, derivation_map_annihilator_closed w hC hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, h_deformation⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    weight_bound_2 _ fun D hD => derivation_coefficient_map.derivation_vanishes_on_basis he hδ h_deformation D (hstab D hD) s a
  have h_forall_b_y : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨approximation_admissibility, h_diff_det⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := L) D'
    obtain ⟨weighted_sum_def_crt_polynomial_factorization, h_norm_ne_zero_4⟩ : ∃ f : Fin g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have weighted_sum_eq_neg_mu : ∀ a, D' (weighted_sum_def_crt_polynomial_factorization a) = -μ a := by
      intro a
      rw [h_norm_ne_zero_4, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have h_radius_bound_3 : ∀ x ∈ W, ∑ a, algebraMap C L (weighted_sum_def_crt_polynomial_factorization a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (h_deformation x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [h_norm_ne_zero_4, map_sub, map_sum, apply_ite (algebraMap C L), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : L, s0 = ∑ a, algebraMap C L (weighted_sum_def_crt_polynomial_factorization a) * w approximation_admissibility a := ⟨_, rfl⟩
    have key : ∀ v : Derivation C L L, v s0 = ∑ a, μ a • w (v.restrictScalars E) a := by
      intro v
      set modular_function_lifted_from_index : Derivation E L L := v.restrictScalars E with h_theta_transformations
      have h_v_cond : ∀ f ∈ C, modular_function_lifted_from_index f = 0 := fun f hf => v.map_algebraMap ⟨f, hf⟩
      have h_weight_cond_2 : determinant_height_bound (⇑w) modular_function_lifted_from_index := (hN modular_function_lifted_from_index).2 h_v_cond
      have commutator_in_r : determinant_height_bound (⇑w) ⁅modular_function_lifted_from_index, approximation_admissibility⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, h_v_cond f hf, map_zero, sub_zero]
        have : approximation_admissibility f = algebraMap C L (D' ⟨f, hf⟩) := h_diff_det ⟨f, hf⟩
        rw [this]
        exact h_v_cond _ (SetLike.coe_mem _)
      have hw1 := h_radius_bound_3 _ ((h_mem_iff_3 _).2 ⟨modular_function_lifted_from_index, h_weight_cond_2, rfl⟩)
      have exists_lift_with_decomposition := h_radius_bound_3 _ ((h_mem_iff_3 _).2 ⟨_, commutator_in_r, rfl⟩)
      have existence_special_eigenvector : ∀ a, v (algebraMap C L (weighted_sum_def_crt_polynomial_factorization a) * w approximation_admissibility a) =
          approximation_admissibility (algebraMap C L (weighted_sum_def_crt_polynomial_factorization a) * w modular_function_lifted_from_index a) + μ a • w modular_function_lifted_from_index a +
            algebraMap C L (weighted_sum_def_crt_polynomial_factorization a) * w ⁅modular_function_lifted_from_index, approximation_admissibility⁆ a := by
        intro a
        have hc : v (w approximation_admissibility a) - approximation_admissibility (w modular_function_lifted_from_index a) = w ⁅modular_function_lifted_from_index, approximation_admissibility⁆ a := hC modular_function_lifted_from_index approximation_admissibility a
        have hl : approximation_admissibility (algebraMap C L (weighted_sum_def_crt_polynomial_factorization a)) = -algebraMap C L (μ a) := by rw [h_diff_det, weighted_sum_eq_neg_mu, map_neg]
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => existence_special_eigenvector a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, exists_lift_with_decomposition, map_zero, zero_add, add_zero]
    have h0 := cone_hypothesis C s0 μ key
    obtain ⟨D, hD, h_sigma_eval_sub⟩ := (h_mem_iff_3 _).1 (he t)
    obtain ⟨v, boolean_component_weight⟩ := derivation_extension_and_kernel_structure.exists_over_prime (C := C) D (fun f => (hN D).1 hD _ f.2)
    have h_denominator_one : v.restrictScalars E = D := Derivation.ext fun x => boolean_component_weight x
    have h1 := h0 v
    rw [key, h_denominator_one] at h1
    have hsum : ∑ a, μ a • w D a = algebraMap C L (D' ⟨e t j, heC t j⟩) := by
      have coroot_commutes_with_other_e : ∀ a, w D a = e t a := fun a => congrFun h_sigma_eval_sub a
      simp only [coroot_commutes_with_other_e, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C L).injective (h1.trans (map_zero _).symm)
  choose e' coroot_commutes_with_other_e using fun s a => derivation_coefficient_map.aeval_zero_implies_algebraic (C := C)
    (derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (K := C) fun D' => h_forall_b_y D' s a)
  have hee : ∀ s, (fun a => algebraMap E L (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C L, coroot_commutes_with_other_e]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := h_deformation _ ((h_mem_iff_3 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span L (Set.range fun j a => algebraMap E L (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E L (e' s a)) ∈ (W : Set (Fin g → L))
      rw [hee s]
      exact he s
    exact (h_mem_iff_3 t).1 (hle ht)

theorem galois_finite_generation_from_derivations [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (cone_hypothesis : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0) :
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin g → E, (∀ v : Fin g → E, (∃ D, w D = fun i => algebraMap E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L), (∀ j, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (t j) ∧
          IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j) := by
  classical
  obtain ⟨m, e, σ, he, hδ, h_deformation⟩ := derivation_extension_and_kernel_structure.submodule_dual_basis_decomposition (LinearMap.range w)
  set Y : Finset L := Finset.univ.image fun p : Fin m × Fin g => e p.1 p.2
  have ramification_idx_eq : ∀ s a, e s a ∈ Y := fun s a => Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨D, hD⟩ := he s
    obtain ⟨D', hD'⟩ := hτ D
    have hmem : (fun i => τ (e s i)) ∈ LinearMap.range w := ⟨D', by rw [← hD', hD]⟩
    have h := congrFun (h_deformation _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, apply_ite τ, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  · intro μ hμ
    have hst : ∀ D : Derivation E L L, determinant_height_bound (⇑w) D ↔ ∀ s a, D (e s a) = 0 := by
      intro D
      constructor
      · intro hD
        refine derivation_coefficient_map.derivation_vanishes_on_basis he hδ h_deformation D ?_
        rintro x ⟨u, rfl⟩
        obtain ⟨s, hs⟩ := hD u
        exact ⟨s, hs.symm⟩
      · intro hD u
        obtain ⟨s, hs⟩ := derivation_coefficient_map.derivation_preserves_span_derivation_coefficient_map he h_deformation D hD (LinearMap.mem_range_self _ u)
        exact ⟨s, hs.symm⟩
    set F := IntermediateField.adjoin E (Y : Set L)
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
    have h_phi_in_intermediate_field : ∀ s a, e s a ∈ F := fun s a => IntermediateField.subset_adjoin E _ (ramification_idx_eq s a)
    have h_det_height_bound : ∀ D : Derivation E L L, determinant_height_bound (⇑w) D ↔ ∀ y ∈ Y, D y = 0 := by
      intro D
      rw [hst]
      constructor
      · intro hD y hy
        obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hD s a
      · intro hD s a
        exact hD _ (ramification_idx_eq s a)
    let C : IntermediateField E L := (algebraicClosure F L).restrictScalars E
    have hN : ∀ D : Derivation E L L, determinant_height_bound (⇑w) D ↔ ∀ f ∈ C, D f = 0 := by
      intro D
      rw [h_det_height_bound]
      constructor
      · intro hD f hf
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
        exact derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure D (S := (Y : Set L)) hD hf
      · intro hD y hy
        apply hD
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin E _ hy⟩ : F)
    have weight_bound_2 : ∀ f, (∀ D : Derivation E L L, determinant_height_bound (⇑w) D → D f = 0) → f ∈ C := by
      intro f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish fun D => ?_
      refine hf (D.restrictScalars E) ((h_det_height_bound _).2 fun y hy => ?_)
      exact D.map_algebraMap ⟨y, IntermediateField.subset_adjoin E _ hy⟩
    obtain ⟨m', c, hc⟩ := galois_descendant_lie_algebra_condition w hC cone_hypothesis C hN weight_bound_2
    let φ : (Fin g → L) →ₗ[L] L := ∑ i, algebraMap E L (μ i) • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, μ i • x i := fun x => by
      simp [φ, Algebra.smul_def]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ D, determinant_height_bound (⇑w) D → ∑ i, μ i • w D i = 0 := by
      intro D hD
      have hle : Submodule.span L (Set.range fun j a => algebraMap E L (c j a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        obtain ⟨degree_bound_with_growth, -, h_deriv_bound_4⟩ := (hc _).2 (Submodule.subset_span ⟨j, rfl⟩)
        have h := hμ (c j) ⟨degree_bound_with_growth, h_deriv_bound_4⟩
        change φ _ = 0
        rw [hφ]
        simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
      have h := hle ((hc (w D)).1 ⟨D, hD, rfl⟩)
      rw [LinearMap.mem_ker, hφ] at h
      exact h
    obtain ⟨N, y, hy⟩ : ∃ (N : ℕ) (y : Fin N → F), IsTranscendenceBasis E y := by
      have hgen : IntermediateField.adjoin E
          (Set.range fun p : (Y : Set L) => (⟨p, IntermediateField.subset_adjoin E _ p.2⟩ : F)) = ⊤ := by
        apply F.lift_injective
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
        refine congrArg (IntermediateField.adjoin E) ?_
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact p.2
        · intro hx
          exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact derivation_extension_and_kernel_structure.transcendence_basis_exists_from_adjoin_top (C := F) (K := F) hgen
    obtain ⟨b, hb⟩ := derivation_extension_and_kernel_structure.dual_basis_existence_and_ratio (K := L) hy
    choose u hu using fun j => derivation_extension_and_kernel_structure.lift_derivation_to_base (K := L) (b j)
    have huy : ∀ j k, u j (y k : L) = if j = k then 1 else 0 := fun j k => by
      rw [← hb j k, ← hu j]
      rfl
    have derivation_vanishes : ∀ D : Derivation E L L, (∀ k, D (y k : L) = 0) → determinant_height_bound (⇑w) D := by
      intro D hD
      rw [hst]
      intro s a
      have h := derivation_extension_and_kernel_structure.derivation_vanishes_on_adjoin_algebraic_derivation_extension_and_kernel_structure (D.compAlgebraMap F) (S := Set.range y)
        (x := ⟨e s a, h_phi_in_intermediate_field s a⟩) (by rintro _ ⟨k, rfl⟩; exact hD k) (hy.isAlgebraic_field.isAlgebraic _)
      simpa [Derivation.compAlgebraMap_apply] using h
    refine ⟨N, fun j => ∑ i, μ i • w (u j) i, fun j => (y j : L), fun j => ⟨?_, ?_⟩, fun D => ?_⟩
    · refine derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (E := F) fun D => ?_
      set h_triple_2 : Derivation E L L := D.restrictScalars E
      have h_d_eq_eval : ∀ k, h_triple_2 (y k : L) = 0 := fun k => D.map_algebraMap (y k)
      have commutator_in_r : determinant_height_bound (⇑w) ⁅h_triple_2, u j⁆ := derivation_vanishes _ fun k => by
        rw [Derivation.commutator_apply, huy, h_d_eq_eval, map_zero, sub_zero]
        split_ifs <;> simp
      have h1 := house_zero_eq_zero_house_function_and_theta_polynomials h_triple_2 (derivation_vanishes h_triple_2 h_d_eq_eval)
      have h2 := house_zero_eq_zero_house_function_and_theta_polynomials _ commutator_in_r
      show h_triple_2 (∑ i, μ i • w (u j) i) = 0
      have h4 : ∀ i, h_triple_2 (μ i • w (u j) i) = μ i • (u j (w h_triple_2 i)) + μ i • w ⁅h_triple_2, u j⁆ i := fun i => by
        rw [Derivation.map_smul, ← smul_add]
        congr 1
        rw [← hC h_triple_2 (u j) i]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, add_zero]
      have h3 : ∑ i, μ i • u j (w h_triple_2 i) = u j (∑ i, μ i • w h_triple_2 i) := by
        rw [map_sum]
        simp only [Derivation.map_smul]
      rw [h3, h1, map_zero]
    · exact isAlgebraic_algebraMap (y j)
    · set D' : Derivation E L L := D - ∑ j, D (y j : L) • u j with hD'
      have deriv_zero_x : ∀ k, D' (y k : L) = 0 := fun k => by
        simp [hD', huy]
      have h := house_zero_eq_zero_house_function_and_theta_polynomials D' (derivation_vanishes D' deriv_zero_x)
      have hw : w D' = w D - ∑ j, D (y j : L) • w (u j) := by
        rw [hD', map_sub, map_sum]
        simp only [map_smul]
      rw [hw] at h
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sub,
        Finset.sum_sub_distrib] at h
      rw [sub_eq_zero] at h
      rw [h]
      simp only [Finset.smul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring

end valuation_height_bounds_4.derivation_height_main.derivation_lie_algebra_galois
