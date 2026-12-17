module
public import Proofs.span_dual_characterization
public import Proofs.derivation_separability
public import Proofs.denominator_clearing_extension
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open MvPolynomial

namespace dual_basis_nonvanishing_extension
open main_implications_chain

theorem dual_basis_characterization {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, coroot_commutes_with_other_e, -, h_deformation⟩ := derivation_extension_and_kernel_structure.lift_coefficient_prescription (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have exp_nilpotent_intertiner : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [exp_nilpotent_intertiner, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (map_preserves_span_valuation_power_approximation (coroot_commutes_with_other_e s))
  · intro i
    rw [exp_nilpotent_intertiner]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (h_deformation (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem valuation_subring_finiteness (hIS : def_main_prop_9) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : abelian_function_data ρ) (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.pointed_stalk_hom E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness γ x → def_valuation_dominance ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.pointed_stalk_hom E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.base_point_condition o x ∧ gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness P x :=
    fun P => gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative hρ (P : ω.pointed_stalk_hom E)
  choose gamma_bound_to_self_bound witt_index_inr_inr_inr_inl hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (witt_index_inr_inr_inr_inl P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (witt_index_inr_inr_inr_inl P) (hxc P).2).2 ⟨gamma_bound_to_self_bound P, (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end dual_basis_nonvanishing_extension

open derivation_coefficient_map main_implications_chain dual_basis_nonvanishing_extension

theorem chain_of_hypotheses_prop_derivation_height_main_2 : dual_basis_nonvanishing_extension := by
  intro hCK h_subset_2 hSI hIS hFG h_nonneg_product_9 k _ _ r ι ρ hρ ω G hSp h_span_ideal _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, weight_bound_2⟩ := hCK k r ι ρ hρ ω hSp h_span_ideal E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have coroot_commutes_with_other_e : ∀ t, (∃ D, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ∧ derivation_to_coefficient_map ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, is_homogeneous_2⟩ := dual_basis_characterization e
  have norm_lam_lt : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D ∧ derivation_to_coefficient_map ω o ξ D = t :=
    fun t ht => (coroot_commutes_with_other_e t).2 ((is_homogeneous_2 K t).1 ht)
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ D' : Derivation E C C, D' = 0
  · have h_forall_b_y : ∀ D : Derivation E K K, determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := aeval_zero_implies_algebraic (C := C)
        (derivation_extension_and_kernel_structure.algebraic_iff_all_derivations_vanish (K := C) (x := ⟨f, hf⟩) fun D' => by rw [cubic_diophantine_bound_for_helper_fn D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← coroot_commutes_with_other_e t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, h_forall_b_y D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at cubic_diophantine_bound_for_helper_fn
    obtain ⟨D', hD'⟩ := cubic_diophantine_bound_for_helper_fn
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, weight_bound_2 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← frame_derivative_formula]
      exact hf v
    have h_radius_bound_4 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0 := by
      intro v i
      have h_weight_cond_2 : determinant_height_bound (derivation_to_coefficient_map (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (is_homogeneous_2 K _).2 ((coroot_commutes_with_other_e _).1 ⟨_, h_weight_cond_2, rfl⟩) i
    have h_cancel_lam : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (is_homogeneous_2 E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.gen_element_of_index_schanuel_main_existence a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, h_sigma_eval_sub⟩ := (coroot_commutes_with_other_e _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, frame_derivative_formula⟩ := derivation_extension_and_kernel_structure.exists_place_over_prime (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext frame_derivative_formula]
      exact (derivation_coefficient_map_spec ω o ξ D a).symm.trans (congrFun h_sigma_eval_sub a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := h_subset_2 k r ι ρ hρ ω G hSp h_span_ideal E C K o ξ h hξ hmax m p e lam h_cancel_lam h_radius_bound_4 homogeneous_form_eval_diophantine_approximation_main_2
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have quadratic_form_real_part_nonnegativity : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ quadratic_form_real_part_nonnegativity]
    have h_derivation_prop_4 : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := derivation_extension_and_kernel_structure.extend_derivation_C_to_K (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, h_exists_f_3, h_field_5⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', monic_poly_witness, -, h_map_eq⟩ := nonvanishing_extension_lemma ξ hξ (fun j l => algebraMap C K (y j l)) F h_exists_f_3
    obtain ⟨T₁, hT₁⟩ := valuation_subring_finiteness hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (pair_multiset_count ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, h_witness_140⟩ := h_nonneg_product_9 k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, h_derivation_prop_4 j⟩) ⟨D', hD'⟩
      (fun _ h0 => derivation_zero_under_separability (w' := w) hN' norm_lam_lt one_pos hrel hSp h hξ h0)
      (fun _ hs => derivation_zero_under_condition (w' := w) hN' norm_lam_lt one_pos hrel hSp h_span_ideal h hξ hs) F' monic_poly_witness (T₁ ∪ T₂)
    have h_aeval_eq_20 : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (pair_multiset_count ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := h_map_eq (rename (fun i => (some i.1, i.2)) q) (by
      rw [h_aeval_eq_20]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, h_in_support_4⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := h_in_support_4 (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', h_x_prime, x_prime_expansion, h_mem_spec, h_x_prop, h_x_in_q⟩ := hx₀ x (fun l => h_field_5 γ hγ x o hx hxo l) hxq h_in_support_4
    obtain ⟨O, product_in_graded_ideal, hnot⟩ := h_witness_140 (fun i => x' (some i.1, i.2)) (fun i => x_prime_expansion _)
      (fun q₁ hq₁ => by
        have h1 := h_mem_spec (rename (fun i => (some i.1, i.2)) q₁) (by rw [h_aeval_eq_20, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at h_x_in_q
        exact h_x_in_q)
    have hint : def_valuation_dominance ω.Λ O x := hT₁ O (fun t ht => product_in_graded_ideal t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : def_valuation_dominance ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext h_x_prime
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' h_mem_spec h_x_prop O (fun t ht => product_in_graded_ideal t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end valuation_height_bounds_3.derivation_height_main
