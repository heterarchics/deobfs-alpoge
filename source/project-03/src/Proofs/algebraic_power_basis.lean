module
public import Proofs.transcendental_valuation_li

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}

theorem transcendental_adjoin_top [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental index_degree (R.reduce_element x))
    (hK : adjoin index_degree (Set.range fun f : K => R.reduce_element (algebraMap K L f)) = ⊤) :
    Submodule.span index_degree⟮R.reduce_element x⟯ (Set.range fun f : K => R.reduce_element (algebraMap K L f)) = ⊤ := by
  have := transcendental_finite_dimensional_valuation_derivation_degree hx
  set S := Set.range fun f : K => R.reduce_element (algebraMap K L f)
  have hmul : ∀ {a b : sum_type_with_bool_pair}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.coeff_mul_2 hf hg]⟩
      · exact ⟨0, by simp [R.coeff_of_not_mem_support hg]⟩
    · exact ⟨0, by simp [R.coeff_of_not_mem_support hf]⟩
  have house_one_le_one_house_function_and_theta_polynomials : (1 : sum_type_with_bool_pair) ∈ S := ⟨1, by simp⟩
  let M : Submonoid sum_type_with_bool_pair := ⟨⟨S, hmul⟩, house_one_le_one_house_function_and_theta_polynomials⟩
  have htop : adjoin index_degree⟮R.reduce_element x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin index_degree S := hK ▸ IntermediateField.mem_top
    have hle : adjoin index_degree S ≤ (adjoin index_degree⟮R.reduce_element x⟯ S).restrictScalars index_degree :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set sum_type_with_bool_pair) from rfl, Submonoid.closure_eq] at h
  exact h

theorem transcendental_reduction_element.algebraic_element_power_basis [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.transcendental_reduction_element (algebraMap K L x))
    (hK : adjoin index_degree (Set.range fun f : K => R.reduce_element (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.base_change_fiber_data (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := transcendental_finite_dimensional_valuation_derivation_degree hx.transcendental
  set S := Set.range fun f : K => R.reduce_element (algebraMap K L f)
  obtain ⟨b, h_lin_indep_4, h_deformation, hli⟩ := exists_linearIndependent index_degree⟮R.reduce_element (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have kernel_nonzero : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := h_deformation.trans (transcendental_adjoin_top hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (h_lin_indep_4 (e j).2).choose
  have hy : (fun j => R.reduce_element (algebraMap K L (y j))) = fun j => ((e j : b) : sum_type_with_bool_pair) :=
    funext fun j => (h_lin_indep_4 (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.coeff_of_not_mem_support h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : sum_type_with_bool_pair)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, h_deformation]
    exact transcendental_adjoin_top hx.transcendental hK

theorem transcendental_reduction_element.algebraic_power_basis_exists [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {x : L} (hx : R.transcendental_reduction_element x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.base_change_fiber_data x y := by
  obtain ⟨n, y, h⟩ := transcendental_reduction_element.algebraic_element_power_basis (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.valuation_surjective_derivation_preserves_valuation_lt_one_group z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem full_degree_preservation_over_subfield.algebraic_power_basis_exists [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {K : Type} [Field K] [Algebra K L] (h : R.full_degree_preservation_over_subfield K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.base_change_fiber_data (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.h_trans_reduction
  exact ⟨x, hx.algebraic_element_power_basis h.adjoin_conjugate_ranges_is_top⟩

theorem transcendental_reduction_element.algebraic_power_basis_from_generator [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {x y : L} (hx : R.transcendental_reduction_element x) (hy : y ∈ R.W)
    (hgen : adjoin index_degree {R.reduce_element x, R.reduce_element y} = ⊤) :
    R.base_change_fiber_data x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := transcendental_finite_dimensional_valuation_derivation_degree hx.transcendental
  have htop : index_degree⟮R.reduce_element x⟯⟮R.reduce_element y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := index_degree), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral index_degree⟮R.reduce_element x⟯ (R.reduce_element y) := .of_finite _ _
  have total_coeff_degree : (minpoly index_degree⟮R.reduce_element x⟯ (R.reduce_element y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent index_degree⟮R.reduce_element x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.reduce_element y ^ (j : ℕ) := by
    rw [← total_coeff_degree]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.reduce_element (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.reduce_element y ^ (j : ℕ) :=
    funext fun j => R.coeff_pow_x _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem transcendental_reduction_element.algebraic_power_basis_from_separating [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {x : L} (hx : R.transcendental_reduction_element x)
    (hs : dual_separation_condition index_degree (R.reduce_element x)) :
    ∃ y ∈ R.W, R.base_change_fiber_data x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := transcendental_finite_dimensional_valuation_derivation_degree hx.transcendental
  have : Algebra.IsSeparable index_degree⟮R.reduce_element x⟯ sum_type_with_bool_pair := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element index_degree⟮R.reduce_element x⟯ sum_type_with_bool_pair
  obtain ⟨y, hy, rfl⟩ := R.valuation_surjective_derivation_preserves_valuation_lt_one_group α
  refine ⟨y, hy, hx.algebraic_power_basis_from_generator hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
