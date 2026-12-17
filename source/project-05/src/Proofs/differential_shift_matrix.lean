module
public import Proofs.conj_derivation_linear_map

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
open MvPolynomial prop_main_implication_group2

theorem differential_shift_matrix_representation (S : number_field_setup) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (Φ : Polynomial ℤ) (hn : 1 ≤ Φ.natDegree)
    (tree_truncation_data : Fin (Φ.natDegree + 1) → S.G.pointed_stalk_hom Ω₁) (s : Ω₁ ≃ₐ[S.k] Ω₁) (τ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E Ω₁ a) = algebraMap S.E Ω₁ (τ a)) (hτ : ∀ b a, τ (lam b a) = lam b a)
    (hshift : ∀ i : Fin Φ.natDegree, S.G.map S.homogeneous (s : Ω₁ →ₐ[S.k] Ω₁) (tree_truncation_data i.castSucc) = tree_truncation_data i.succ)
    (hrel : ∀ (D : Derivation S.E Ω₁ Ω₁) (b : Fin p),
      ∑ i : Fin (Φ.natDegree + 1), (Φ.coeff i : Ω₁) * ∑ a, lam b a • S.derivation_component D (tree_truncation_data i) a = 0) :
    ∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin Φ.natDegree × Fin p) =>
        ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1.castSucc) a),
      ∃ u ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin Φ.natDegree × Fin p) =>
        ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1.castSucc) a),
        (fun i => s (v i)) = ((companion_matrix_block Φ p).map (algebraMap ℚ Ω₁)).mulVec u := by
  classical
  let W : Derivation S.E Ω₁ Ω₁ →ₗ[Ω₁] (Fin Φ.natDegree × Fin p → Ω₁) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.derivation_component D (tree_truncation_data ib.1.castSucc) a
      map_add' := fun D D' => by
        funext ib
        simp only [extended_derivation_additive, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [derivation_smul_eq_smul_map, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  have h_linear_equivariant : ∀ b a (x : Ω₁), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, hs, hτ, ← Algebra.smul_def]
  have hvs : ∀ D (i : Fin Φ.natDegree) a, s (S.derivation_component D (tree_truncation_data i.castSucc) a) =
      S.derivation_component (conj S s.toRingEquiv τ hs D) (tree_truncation_data i.succ) a := by
    intro D i a
    rw [← hshift i, conj_equiv_commutes_map S s τ hs]
  have hlead : (Φ.leadingCoeff : Ω₁) ≠ 0 := by
    have : Φ ≠ 0 := by
      rintro rfl
      simp at hn
    exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
  have reduce_polynomial_identity_to_S : ∀ D, (fun ib => s (W D ib)) =
      ((companion_matrix_block Φ p).map (algebraMap ℚ Ω₁)).mulVec (W (conj S s.toRingEquiv τ hs D)) := by
    intro D
    funext ib
    rw [companion_matrix_mulVec_formula]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, h_linear_equivariant, hvs]
    split_ifs with h
    · have e : ib.1.succ = (⟨(ib.1 : ℕ) + 1, h⟩ : Fin Φ.natDegree).castSucc := Fin.ext (by simp)
      rw [e]
    · have hi : (ib.1 : ℕ) + 1 = Φ.natDegree := by omega
      have e : ib.1.succ = Fin.last Φ.natDegree := Fin.ext (by simp [hi])
      have hr := hrel (conj S s.toRingEquiv τ hs D) ib.2
      rw [Fin.sum_univ_castSucc] at hr
      simp only [Fin.val_castSucc, Fin.val_last, Polynomial.coeff_natDegree] at hr
      rw [e, eq_div_iff hlead]
      linear_combination hr
  intro v boolean_component_weight
  change v ∈ Submodule.span Ω₁ (Set.range W) at boolean_component_weight
  rw [← LinearMap.coe_range, Submodule.span_eq] at boolean_component_weight
  obtain ⟨D, rfl⟩ := boolean_component_weight
  exact ⟨W (conj S s.toRingEquiv τ hs D), Submodule.subset_span ⟨conj S s.toRingEquiv τ hs D, rfl⟩, reduce_polynomial_identity_to_S D⟩

end valuation_height_bounds_4.derivation_height_main.transitive_chain_implication
