import Proofs.derivation_height_bounds_2

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.D.block_matrix_decomposition_2
open MvPolynomial hiding funext

theorem sigma_tendsto_at_top (L : Type) [Field L] : ∃ (K : Type) (_ : Field K) (π : (ℕ → L) →+* K), ∀ a, π a = 0 → {n | a n = 0}.Infinite :=
  ⟨Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) L, inferInstance, Filter.Germ.coeRingHom _, fun _ h f => f.notMem_hyperfilter (Filter.Germ.coe_eq.1 h)⟩

theorem from_avg (lower_half_digit : polynomial_action_properties) (fourier_transform_sum_a_identity : derivation_frame_existence.derivation_axioms) {s N : ℕ} {L : Type} [Field L] [CharZero L] {F : approximate_eigen_valuation s N L} {I : Fin N × Fin N → tree_node_tree_pullback_submodule s N →₀ ℕ} (t : (jacobian_coefficient_matrix I F).det ≠ 0) :
    {g : GL (Fin N) L | matrix_substitution_polynomial g.val F = F}.Finite := by
  suffices ∀ i j, ((fun g : GL (Fin N) L => g.val i j) '' {g | matrix_substitution_polynomial g.val F = F}).Finite from .of_finite_image (f := Units.val)
    ((Set.Finite.pi' fun i => Set.Finite.pi' (this i)).subset (Set.forall_mem_image.2 fun g m i j => ⟨g, m, rfl⟩)) Units.val_injective.injOn
  intro i j
  by_contra inf
  choose g g1 g2 using fun n => (Set.Infinite.natEmbedding _ inf n).2
  have inj : Function.Injective fun n => (g n).val i j := fun a b e => (Set.Infinite.natEmbedding _ inf).injective (Subtype.ext ((g2 a).symm.trans (e.trans (g2 b))))
  obtain ⟨K, _, π, hπ⟩ := sigma_tendsto_at_top L
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin N) (Fin N) (ℕ → L), ∀ n, G.map (Pi.evalRingHom (fun _ => L) n) = (g n).val := ⟨fun a b n => (g n).val a b, fun _ => rfl⟩
  let _ := (π.comp (algebraMap L (ℕ → L))).toAlgebra
  have := charZero_of_injective_algebraMap (algebraMap L K).injective
  have e1 : matrix_substitution_polynomial G (map (algebraMap L (ℕ → L)) F) = map (algebraMap L (ℕ → L)) F := MvPolynomial.ext _ _ fun α => funext fun n => by
    have := ((lower_half_digit s N _ (map (algebraMap L (ℕ → L)) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) n)).1 G
    rw [hG, map_map, show (Pi.evalRingHom (fun _ => L) n).comp (algebraMap L (ℕ → L)) = RingHom.id L from rfl, map_id, show matrix_substitution_polynomial (g n).val F = F from g1 n] at this
    rw [coeff_map]
    exact (coeff_map (Pi.evalRingHom (fun _ => L) n) _ α).symm.trans (congrArg (·.coeff α) this)
  obtain ⟨γ, hγ⟩ := (Matrix.isUnit_iff_isUnit_det (G.map π)).2 (Ne.isUnit fun z => (hπ _ ((π.map_det G).trans z)).nonempty.elim fun n q =>
    (g n).det_ne_zero (hG n ▸ ((Pi.evalRingHom (fun _ => L) n).map_det G).symm.trans q))
  have e2 := ((lower_half_digit s N _ (map (algebraMap L (ℕ → L)) F)).2.2.2.2.2.1 K π).1 G
  rw [e1, map_map, ← hγ] at e2
  have al := ((fourier_transform_sum_a_identity L K).1 ∅ (γ.val i j)).2 fun D _ => by
    have z : derivation_coefficient_map_ideal_saturation_main_theorems (D.restrictScalars ℚ) (map (π.comp (algebraMap L (ℕ → L))) F) = 0 := MvPolynomial.ext _ _ fun α =>
      (((lower_half_digit s N K _).2.2.2.2.2.2.2.2.2 ℚ _).1 α).trans ((congrArg _ (coeff_map _ _ _)).trans (D.map_algebraMap _))
    exact congrFun (congrFun (algebraic_specialization_bounds.power_product_in lower_half_digit γ (I := I) (by
      rw [((lower_half_digit s N L F).2.2.2.2.2.1 K _).2.2.1]
      exact (RingHom.map_det _ _).symm.trans_ne ((map_ne_zero _).2 t)) _ z (e2 ▸ z)) i) j
  rw [IntermediateField.adjoin_empty, hγ] at al
  obtain ⟨P, p0, hP⟩ := al.restrictScalars L
  refine hπ (P.aeval (G i j)) ((Polynomial.hom_eval₂ P _ π _).trans hP) ((P.finite_setOf_isRoot p0).preimage inj.injOn |>.subset fun n q => ?_)
  have := Polynomial.hom_eval₂ P (algebraMap L (ℕ → L)) (Pi.evalRingHom (fun _ => L) n) (G i j)
  rw [show Pi.evalRingHom (fun _ => L) n (G i j) = (g n).val i j from congrFun (congrFun (hG n) i) j] at this
  exact this.symm.trans q

end ideal_saturation_main_theorems.D.block_matrix_decomposition_2
