import Proofs.cross_ratio_encoding
import Proofs.span_orthogonality_finvec
import Proofs.subalgebra_integral_norm
import Proofs.gauss_sum_congruence
import Proofs.matrix_rank_span_orthogonality

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec ring_automorphism_lifting.K

open private matrix_rank_equals_span_finite_rank from Proofs.matrix_rank_span_orthogonality

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic} {K : field_structure_def}

def configuration_type_solution_search_encoding.absolute_value_bounds (φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic) (β : Module.Basis (Fin n) ℚ K) (x : configuration_type_solution_search_encoding n g k f) (c : auxiliary_data_structure_matrix_quadratic_forms g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.2.2.mv_to_adjoin β) A

private theorem option_matrix_rank_criterion (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β] (w : β → short_element_data f)
    (A : α → β → short_element_data f) : matrix_rank (fun z : Option α => z.elim w A) ≠ matrix_rank A ↔
      ∃ v : β → algebraic_closure_Q_galois_stabilizer_arithmetic, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [matrix_rank_equals_span_finite_rank h, matrix_rank_equals_span_finite_rank h, Option.range_eq, ← not_iff_not, not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_, fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule algebraic_closure_Q_galois_stabilizer_arithmetic _ => Module.finrank algebraic_closure_Q_galois_stabilizer_arithmetic W) (Submodule.span_insert_eq_span m)
  · simp only [span_orthogonal_complement_characterization, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem coefficient_relation_transfer (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → short_element_data f}
    {v : Fin m → genus_k_level_type g k → short_element_data f} {v' : Fin m' → genus_k_level_type g k → short_element_data f} {c : auxiliary_data_structure_matrix_quadratic_forms g k m}
    {c' : auxiliary_data_structure_matrix_quadratic_forms g k m'} (ho : c.origin = φ ∘ o) (ratio_le_sum_cross : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i, c'.value i = φ ∘ v' i)
    (S : Finset (genus_k_level_type g k × genus_k_level_type g k)) : proportional_to_val q d o v v' S ↔ c.proportional_to_val c' q d S := by
  refine and_congr (by simp only [congruence_iff_lattice_translation, zero_add, Finset.mem_coe]) ?_
  simp only [option_matrix_rank_criterion h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G => exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ratio_le_sum_cross, hv', mul_sub, sub_eq_zero, Finset.sum_mul, mul_assoc]

private theorem sub_matrix_compat_iff (h : Function.Injective φ) {m : ℕ} {v : Fin m → genus_k_level_type g k → short_element_data f}
    {c : auxiliary_data_structure_matrix_quadratic_forms g k m} (ratio_le_sum_cross : ∀ i, c.value i = φ ∘ v i) {r : short_element_data f} {γ : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic}
    (hγ : ∀ x, γ (φ x) = φ (alt_preserves_relation r x)) (l l' : genus_k_level_type g k) : perm_preserves_agreement_sets r v l l' ↔ c.perm_preserves_agreement_sets γ l l' := by
  simp only [perm_preserves_agreement_sets, auxiliary_data_structure_matrix_quadratic_forms.perm_preserves_agreement_sets, ratio_le_sum_cross, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem galois_descent_structure.consistency_equivalence {Z : Finset (short_element_data f)} (h : galois_descent_structure Z φ) {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → short_element_data f} (hκ : ∀ i, φ (κ i) = β i) {x y : configuration_type_solution_search_encoding n g k f} {c c'} (hx : x.absolute_value_bounds φ β c) (hy : y.absolute_value_bounds φ β c') :
    related_configurations Z κ q d x y ↔ c.auxiliary_prop_structure c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : sub_module_monotone_structure (16 * k * scaled_tower_exponent_bound g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * scaled_tower_exponent_bound g k) • t) := by
    simp only [congruence_iff_lattice_translation, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (genus_k_level_type g k × genus_k_level_type g k)) :
      (S.image Prod.swap : Set (genus_k_level_type g k × genus_k_level_type g k)) = Prod.swap ⁻¹' (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have E_element_sum_zero (S : Finset (genus_k_level_type g k × genus_k_level_type g k)) : (∀ r ∈ Z, (∀ i, alt_preserves_relation r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, perm_preserves_agreement_sets r x.2.1.2 p.1 p'.1 ∧ perm_preserves_agreement_sets r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : stabilizer_of_intermediate_field K, ∀ p ∈ S, ∃ p' ∈ S, c.perm_preserves_agreement_sets γ.1 p.1 p'.1 ∧ c'.perm_preserves_agreement_sets γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [sub_matrix_compat_iff h.injective hx.2.1 hγ, sub_matrix_compat_iff h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [sub_matrix_compat_iff h.injective hx.2.1 hγ, sub_matrix_compat_iff h.injective hy.2.1 hγ]
      exact H ⟨γ, basis_membership_in_subalgebra β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ algebraic_closure_Q_galois_stabilizer_arithmetic)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [related_configurations, double, E_element_sum_zero, coefficient_relation_transfer h.injective hx.1 hx.2.1 hy.2.1,
    coefficient_relation_transfer h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.E_element_sum_zero, l.forward, l.backward⟩

theorem solution_encoding_type.is_injective_solution_search_encoding_2 : Function.Injective (solution_encoding_type.encode_2 (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem is_member_of_nonempty_finset {S : Finset (Finset (solution_encoding_type n))} (h : S.Nonempty) : optimal_solution_union S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.encode_2) h
  have sum (a : Finset (solution_encoding_type n)) : ∑ i ∈ a.image solution_encoding_type.encode_2, 2 ^ i = ∑ x ∈ a, 2 ^ x.encode_2 :=
    Finset.sum_image solution_encoding_type.is_injective_solution_search_encoding_2.injOn
  rwa [optimal_solution_union, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha => ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective solution_encoding_type.is_injective_solution_search_encoding_2 (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end matrix_quadratic_forms_2.solution_search_encoding
