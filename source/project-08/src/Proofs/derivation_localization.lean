module

public import Proofs.algebra_hom_evaluation_unique

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace derivation_localization_and_maximal_ideal

open Polynomial omega_dual_trace alg_hom_evaluation

section Deriv

variable {k L : Type} [Field k] [Field L] [Algebra k L] (δ : Derivation k L L)

def apply_derivation_to_poly (q : L[X]) : L[X] := ∑ n ∈ Finset.range (q.natDegree + 1), monomial n (δ (q.coeff n))

theorem apply_derivation_coeff (q : L[X]) (n : ℕ) : (apply_derivation_to_poly δ q).coeff n = δ (q.coeff n) := by
  rw [apply_derivation_to_poly, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun hn => by
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by simp at hn; omega), map_zero])]
  exact if_pos rfl

theorem apply_derivation_degree_le (q : L[X]) : (apply_derivation_to_poly δ q).natDegree ≤ q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [apply_derivation_coeff, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]

theorem derivative_of_aeval_degree_and_log_height_estimates {E : Type} [Field E] [Algebra k E] [Algebra L E] (D : Derivation k E E)
    (hD : ∀ c, D (algebraMap L E c) = algebraMap L E (δ c)) (u : E) (hu : D u = 0) (q : L[X]) :
    D (aeval u q) = aeval u (apply_derivation_to_poly δ q) := by
  rw [aeval_eq_sum_range, apply_derivation_to_poly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [aeval_monomial, Algebra.smul_def, Derivation.leibniz, Derivation.leibniz_pow, hu, hD]
  simp [mul_comm]

end Deriv

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} (Y : ramification_data_heights_valuations_kahler P)

theorem pd_aeval_in_span (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (q : P.L[X]) :
    Y.pd j (aeval (Y.y 𝓑.t) q) = aeval (Y.y 𝓑.t) (apply_derivation_to_poly (P.pd j) q) :=
  derivative_of_aeval_degree_and_log_height_estimates (P.pd j) (Y.pd j) (Y.pd_commutes_algebra_map j) _ (Y.pd_vanishes j _) q

theorem pd_commutes_with_vmap (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) (a : Fin (𝓑.m + 1) → P.L[X]) :
    Y.pd j (lifted_linear_combination 𝓑 Y.y a) = lifted_linear_combination 𝓑 Y.y (fun l => apply_derivation_to_poly (P.pd j) (a l)) := by
  simp only [lifted_linear_combination, map_sum, Derivation.leibniz, Y.pd_vanishes, pd_aeval_in_span, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [mul_zero, zero_add, mul_comm]

theorem pd_preserves_subalgebra (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) {f : Y.E} (hf : f ∈ image_subalgebra Y) : Y.pd j f ∈ image_subalgebra Y := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨_, (pd_commutes_with_vmap Y j a).symm⟩

def stalk_subring_function_field (𝔭 : Ideal (image_subalgebra Y)) (h_intro_var_12 : 𝔭.IsPrime) : Subalgebra P.L Y.E where
  carrier := {f | ∃ s : image_subalgebra Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ image_subalgebra Y}
  mul_mem' := by
    rintro f g ⟨s, hs, approximation_bound_transfer⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_intro_var_12.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : image_subalgebra Y) : Y.E) * (f * g) = (s * f) * (s' * g) := by push_cast; ring
    rw [e]
    exact mul_mem approximation_bound_transfer hsg
  add_mem' := by
    rintro f g ⟨s, hs, approximation_bound_transfer⟩ ⟨s', hs', hsg⟩
    refine ⟨s * s', h_intro_var_12.mul_notMem hs hs', ?_⟩
    have e : ((s * s' : image_subalgebra Y) : Y.E) * (f + g) = s' * (s * f) + s * (s' * g) := by push_cast; ring
    rw [e]
    exact add_mem (mul_mem s'.2 approximation_bound_transfer) (mul_mem s.2 hsg)
  algebraMap_mem' c := ⟨1, (Ideal.ne_top_iff_one _).1 h_intro_var_12.ne_top, by
    simp⟩

theorem mem_fraction_ring_iff {𝔭 : Ideal (image_subalgebra Y)} {h_intro_var_12 : 𝔭.IsPrime} {f : Y.E} :
    f ∈ stalk_subring_function_field Y 𝔭 h_intro_var_12 ↔ ∃ s : image_subalgebra Y, s ∉ 𝔭 ∧ (s : Y.E) * f ∈ image_subalgebra Y := Iff.rfl

theorem subalgebra_in_localization {𝔭 : Ideal (image_subalgebra Y)} (h_intro_var_12 : 𝔭.IsPrime) {f : Y.E} (hf : f ∈ image_subalgebra Y) :
    f ∈ stalk_subring_function_field Y 𝔭 h_intro_var_12 :=
  ⟨1, (Ideal.ne_top_iff_one _).1 h_intro_var_12.ne_top, by simpa using hf⟩

theorem pd_preserves_localization (j : 𝓑.witt_polynomial_data_index_type ⊕ ι) {𝔭 : Ideal (image_subalgebra Y)} (h_intro_var_12 : 𝔭.IsPrime) {f : Y.E}
    (hf : f ∈ stalk_subring_function_field Y 𝔭 h_intro_var_12) : Y.pd j f ∈ stalk_subring_function_field Y 𝔭 h_intro_var_12 := by
  obtain ⟨s, hs, approximation_bound_transfer⟩ := hf
  refine ⟨s * s, h_intro_var_12.mul_notMem hs hs, ?_⟩
  have e : ((s * s : image_subalgebra Y) : Y.E) * Y.pd j f =
      s * Y.pd j (s * f) - Y.pd j (s : Y.E) * (s * f) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [e]
  exact sub_mem (mul_mem s.2 (pd_preserves_subalgebra Y j approximation_bound_transfer)) (mul_mem (pd_preserves_subalgebra Y j s.2) approximation_bound_transfer)

theorem intersection_of_localizations_is_subalgebra {f : Y.E}
    (h : ∀ (𝔪 : Ideal (image_subalgebra Y)) (h_ne_top_2 : 𝔪.IsMaximal), f ∈ stalk_subring_function_field Y 𝔪 h_ne_top_2.isPrime) : f ∈ image_subalgebra Y := by
  let I : Ideal (image_subalgebra Y) :=
    { carrier := {s | (s : Y.E) * f ∈ image_subalgebra Y}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : image_subalgebra Y) : Y.E) * f ∈ image_subalgebra Y
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by change ((0 : image_subalgebra Y) : Y.E) * f ∈ image_subalgebra Y; simp
      smul_mem' := fun c {a} ha => by
        change ((c * a : image_subalgebra Y) : Y.E) * f ∈ image_subalgebra Y
        push_cast; rw [mul_assoc]; exact mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have : (1 : image_subalgebra Y) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using this
  · obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
    obtain ⟨s, hs, approximation_bound_transfer⟩ := h M hM
    exact absurd (hIM approximation_bound_transfer) hs

theorem distinct_x_values {p q : 𝓑.witt_polynomial_data_index_type ⊕ ι} (h : p ≠ q) : P.x p 𝓑.t ≠ P.x q 𝓑.t := by
  intro he
  have h1 : LinearIndependent k ![(1 : K), 𝓑.t] := by
    rw [LinearIndependent.pair_iff]
    intro s u transcendence_basis_implies_intermediate_field_generation
    by_cases hu : u = 0
    · subst hu
      simp only [zero_smul, add_zero, smul_eq_zero, one_ne_zero, or_false] at transcendence_basis_implies_intermediate_field_generation
      exact ⟨transcendence_basis_implies_intermediate_field_generation, rfl⟩
    · refine absurd ?_ 𝓑.transcendental
      have : 𝓑.t = algebraMap k K (-(s / u)) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one] at transcendence_basis_implies_intermediate_field_generation
        rw [map_neg, map_div₀, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ ((_root_.map_ne_zero _).2 hu),
          mul_comm, transcendence_basis_implies_intermediate_field_generation, zero_div]
      rw [this]
      exact isAlgebraic_algebraMap _
  have hli := P.independent p 2 _ h1
  have hmem : P.x p 𝓑.t ∈ P.sub_2 ({p}ᶜ : Set (𝓑.witt_polynomial_data_index_type ⊕ ι)) := he ▸
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion (Set.mem_compl_singleton_iff.2 (Ne.symm h)) ⟨_, rfl⟩)
  have hc : (P.x p ∘ ![(1 : K), 𝓑.t]) = ![P.x p 1, P.x p 𝓑.t] := by
    ext i; fin_cases i <;> rfl
  rw [hc, LinearIndependent.pair_iff] at hli
  have := (hli ⟨_, hmem⟩ (-1) (by
    change P.x p 𝓑.t * P.x p 1 + (-1 : P.L) * P.x p 𝓑.t = 0
    rw [map_one]; ring)).2
  exact absurd (congrArg Subtype.val this) (by simp)

theorem thm_aeval (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.uniformizer_x p = aeval (Y.y 𝓑.t) (X - C (P.x p 𝓑.t)) := by
  simp [ramification_data_heights_valuations_kahler.uniformizer_x]

theorem y_in_ring_derivation_localization_and_maximal_ideal (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.uniformizer_x p ∈ image_subalgebra Y := thm_aeval Y p ▸ aeval_t_in_adjoin_t Y _

theorem hom_diff_eval (p q : 𝓑.witt_polynomial_data_index_type ⊕ ι) : valuation_apply_x Y q ⟨_, y_in_ring_derivation_localization_and_maximal_ideal Y p⟩ = P.x q 𝓑.t - P.x p 𝓑.t := by
  have e : (⟨Y.uniformizer_x p, y_in_ring_derivation_localization_and_maximal_ideal Y p⟩ : image_subalgebra Y) = ⟨_, aeval_t_in_adjoin_t Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (thm_aeval Y p)
  rw [e, valuation_apply_x, alg_hom_on_polynomial]
  simp

def maximal_ideal_at_p (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Ideal (image_subalgebra Y) := RingHom.ker (valuation_apply_x Y p)

theorem ideal_is_maximal_derivation_localization_and_maximal_ideal (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : (maximal_ideal_at_p Y p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap P.L _ c, by simp⟩

theorem mem_kernel_iff {p : 𝓑.witt_polynomial_data_index_type ⊕ ι} {b : image_subalgebra Y} : b ∈ maximal_ideal_at_p Y p ↔ valuation_apply_x Y p b = 0 :=
  RingHom.mem_ker

theorem ideal_map_injective : Function.Injective (maximal_ideal_at_p Y) := by
  intro p q hpq
  by_contra h
  have hp : (⟨_, y_in_ring_derivation_localization_and_maximal_ideal Y p⟩ : image_subalgebra Y) ∈ maximal_ideal_at_p Y p := by
    rw [mem_kernel_iff, hom_diff_eval, sub_self]
  rw [hpq, mem_kernel_iff, hom_diff_eval, sub_eq_zero] at hp
  exact distinct_x_values (Ne.symm h) hp

theorem mul_compat_derivation_localization_and_maximal_ideal {A : Type} [CommRing A] [Algebra k A] [Algebra P.L A] [IsScalarTower k P.L A]
    (φ : K →ₐ[k] A) (r : P.L[X]) (a : Fin (𝓑.m + 1) → P.L[X]) :
    lifted_linear_combination 𝓑 φ (fun l => r * a l) = aeval (φ 𝓑.t) r * lifted_linear_combination 𝓑 φ a := by
  simp [lifted_linear_combination, Finset.mul_sum, mul_assoc]

def dual_element_at_p (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.E := lifted_linear_combination 𝓑 Y.y (fun l => C (P.x p (𝓑.dual l)))

theorem dual_element_in_ring (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : dual_element_at_p Y p ∈ image_subalgebra Y := ⟨_, rfl⟩

theorem kernel_quotient_eq (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : Y.kernel p = dual_element_at_p Y p / Y.uniformizer_x p := by
  simp [ramification_data_heights_valuations_kahler.kernel, dual_element_at_p, lifted_linear_combination, Algebra.smul_def]

theorem hom_dual_eval_one (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) : valuation_apply_x Y p ⟨_, dual_element_in_ring Y p⟩ = 1 := by
  refine (alg_hom_on_polynomial_tuple Y (P.x p) (fun l => C (P.x p (𝓑.dual l))) (dual_element_in_ring Y p)).trans ?_
  rw [lifted_linear_combination]
  simp only [aeval_C, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul, ← map_sum]
  rw [← map_one (P.x p), ← sum_omega_dual_eq_one 𝓑]
  simp only [map_sum, map_mul, mul_comm]

theorem bezout_like_identity_derivation_localization_and_maximal_ideal (p : 𝓑.witt_polynomial_data_index_type ⊕ ι) (b : image_subalgebra Y) : ∃ c ∈ image_subalgebra Y,
    (b : Y.E) * dual_element_at_p Y p - algebraMap P.L Y.E (valuation_apply_x Y p b) * dual_element_at_p Y p = Y.uniformizer_x p * c := by
  set a := preimage_coeff Y b
  set E : Fin (𝓑.m + 1) → P.L[X] := fun l => C (P.x p (𝓑.dual l))
  set v := valuation_apply_x Y p b
  have boolean_component_weight : v = lifted_linear_combination 𝓑 (P.x p) a := rfl
  set δ : Fin (𝓑.m + 1) → P.L[X] := bilinear_product_poly 𝓑 a E - fun l => C v * E l
  have bounded_integral_power_and_root : ∀ c, (δ c).IsRoot (P.x p 𝓑.t) := by
    intro c
    have ht : ∀ q : k[X], eval (P.x p 𝓑.t) (q.map (algebraMap k P.L)) = P.x p (aeval 𝓑.t q) := fun q => by
      rw [phi_commutes_with_aeval 𝓑 (L := P.L) (P.x p) q, coe_aeval_eq_eval]
    simp only [IsRoot, δ, Pi.sub_apply, eval_sub, eval_mul, eval_C, bilinear_product_poly, eval_finset_sum, E, boolean_component_weight, lifted_linear_combination,
      coe_aeval_eq_eval, ht]
    rw [sub_eq_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_assoc, ← map_mul, omega_dual_expansion, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    ring
  refine ⟨lifted_linear_combination 𝓑 Y.y (fun c => δ c /ₘ (X - C (P.x p 𝓑.t))), ⟨_, rfl⟩, ?_⟩
  rw [thm_aeval, ← mul_compat_derivation_localization_and_maximal_ideal]
  simp_rw [mul_divByMonic_eq_iff_isRoot.2 (bounded_integral_power_and_root _)]
  rw [show δ = bilinear_product_poly 𝓑 a E - fun l => C v * E l from rfl, eval_single_sub, ← eval_single_mul, lifted_combination_smul,
    show lifted_linear_combination 𝓑 Y.y a = b from preimage_coeff_spec Y b]
  rfl

end derivation_localization_and_maximal_ideal
end valuation_height_bounds_4.heights_valuations_kahler
