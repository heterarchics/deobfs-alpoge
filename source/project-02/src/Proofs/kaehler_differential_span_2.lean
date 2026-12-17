module
public import Proofs.kahler_height_bound_scheme

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry V_structure

private theorem germ_function_field_compat {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} {x z : X}
    (hx : x ∈ U) (hz : z ∈ U) (s : Γ(X, U)) :
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ U x hx s) =
      algebraMap (X.presheaf.stalk z) X.functionField (X.presheaf.germ U z hz s) := by
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    Scheme.algebraMap_germ_eq_germToFunctionField]

variable {k : Type} [Field k] {V : V_structure k}

private def kaehler_differential_spanned_by (x : V.X) {n : ℕ} (w : Fin n → Ω[V.K⁄k]) (ω : Ω[V.K⁄k]) : Prop :=
  ∃ c : Fin n → V.X.presheaf.stalk x, ω = ∑ i, algebraMap _ V.K (c i) • w i

private theorem kaehler_differential_spanned_by.zero_2 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} :
    kaehler_differential_spanned_by x w 0 :=
  ⟨0, by simp⟩

private theorem kaehler_differential_spanned_by.add {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : kaehler_differential_spanned_by x w ω₁) (h₂ : kaehler_differential_spanned_by x w ω₂) : kaehler_differential_spanned_by x w (ω₁ + ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩

private theorem kaehler_differential_spanned_by.sub_2 {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω₁ ω₂ : Ω[V.K⁄k]}
    (h₁ : kaehler_differential_spanned_by x w ω₁) (h₂ : kaehler_differential_spanned_by x w ω₂) : kaehler_differential_spanned_by x w (ω₁ - ω₂) := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ - c₂, by simp [sub_smul, Finset.sum_sub_distrib]⟩

private theorem kaehler_differential_spanned_by.smul {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ω : Ω[V.K⁄k]}
    (a : V.X.presheaf.stalk x) (h : kaehler_differential_spanned_by x w ω) :
    kaehler_differential_spanned_by x w (algebraMap _ V.K a • ω) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨fun i => a * c i, by simp [Finset.smul_sum, mul_smul]⟩

private theorem kaehler_differential_spanned_by_adjoin {x : V.X} {n : ℕ} {w : Fin n → Ω[V.K⁄k]} {ι : Type}
    {g : ι → V.K} (hg : ∀ i, kaehler_differential_spanned_by x w (KaehlerDifferential.D k V.K (g i)))
    (hreg : ∀ p ∈ Algebra.adjoin k (Set.range g), formally_rational_at_point x p) {p : V.K}
    (hp : p ∈ Algebra.adjoin k (Set.range g)) :
    kaehler_differential_spanned_by x w (KaehlerDifferential.D k V.K p) := by
  induction hp using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact hg i
  | algebraMap r =>
    rw [Derivation.map_algebraMap]
    exact kaehler_differential_spanned_by.zero_2
  | add y z _ _ ihy ihz =>
    rw [map_add]
    exact ihy.add ihz
  | mul y z hy hz ihy ihz =>
    obtain ⟨a, ha⟩ := hreg y hy
    obtain ⟨b, hb⟩ := hreg z hz
    have h := (ihz.smul a).add (ihy.smul b)
    rwa [ha, hb, ← Derivation.leibniz] at h

private theorem kaehler_differential_spanned_by_algebra_map {x : V.X} {b : Fin (V.M + 1)} (hxb : x ∈ (V.local_deriv_bound b).1)
    {n : ℕ} {w : Fin n → Ω[V.K⁄k]}
    (hg : ∀ i, kaehler_differential_spanned_by x w (KaehlerDifferential.D k V.K (V.coord i / V.coord b)))
    (a : V.X.presheaf.stalk x) :
    kaehler_differential_spanned_by x w (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  have hU : IsAffineOpen (V.local_deriv_bound b).1 := (V.local_deriv_bound b).2
  have hadj : ∀ p ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b),
      formally_rational_at_point x p := fun p hp => (V.formal_rationality_iff b p).2 hp x hxb
  have cone_witt_cond : ∀ r : Γ(V.X, (V.local_deriv_bound b).1), kaehler_differential_spanned_by x w (KaehlerDifferential.D k V.K
      (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r))) := by
    intro r
    refine kaehler_differential_spanned_by_adjoin hg hadj ((V.formal_rationality_iff b _).1 fun z hz => ?_)
    exact ⟨V.X.presheaf.germ _ z hz r, germ_function_field_compat hz hxb r⟩
  let : Algebra Γ(V.X, (V.local_deriv_bound b).1) (V.X.presheaf.stalk x) :=
    (V.X.presheaf.germ _ x hxb).hom.toAlgebra
  have : IsLocalization.AtPrime (V.X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxb⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxb⟩
  obtain ⟨⟨r, s⟩, hrs⟩ :=
    IsLocalization.mk'_surjective (hU.primeIdealOf ⟨x, hxb⟩).asIdeal.primeCompl a
  dsimp only at hrs
  have hspec := IsLocalization.mk'_spec (V.X.presheaf.stalk x) r s
  rw [hrs, RingHom.algebraMap_toAlgebra] at hspec
  obtain ⟨v, frame_derivative_formula⟩ := (IsLocalization.map_units (V.X.presheaf.stalk x) s).exists_left_inv
  rw [RingHom.algebraMap_toAlgebra] at frame_derivative_formula
  have analytic_bound := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) hspec
  have hv' := congrArg (algebraMap (V.X.presheaf.stalk x) V.K) frame_derivative_formula
  rw [map_mul] at analytic_bound hv'
  rw [map_one] at hv'
  have key : KaehlerDifferential.D k V.K (algebraMap _ V.K a) = algebraMap _ V.K v •
      (KaehlerDifferential.D k V.K (algebraMap _ V.K (V.X.presheaf.germ _ x hxb r)) -
        algebraMap _ V.K a • KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ _ x hxb s))) := by
    rw [← analytic_bound, Derivation.leibniz, add_sub_cancel_left, smul_smul, hv', one_smul]
  rw [key]
  exact ((cone_witt_cond r).sub_2 ((cone_witt_cond s).smul a)).smul v

private theorem local_differential_span_on_affine_open [NumberField k] (algebra_map_injective_3 : closed_point_kahler_spanning)
    (V : V_structure k) (D : V.X.IdealSheafData) (hD : is_regular_embedding D) (x' : V.X)
    (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed ({x'} : Set V.X)) :
    ∃ (U : V.X.affineOpens) (f : Fin V.dim → Γ(V.X, U.1)) (J : Finset (Fin V.dim))
      (W : Set V.X), IsOpen W ∧ x' ∈ W ∧ W ⊆ U.1 ∧ D.ideal U = Ideal.span {∏ i ∈ J, f i} ∧
      ∀ (x : V.X) (hx : x ∈ U.1), x ∈ W → ∀ a : V.X.presheaf.stalk x,
        kaehler_differential_spanned_by x (fun i => KaehlerDifferential.D k V.K
          (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx (f i))))
          (KaehlerDifferential.D k V.K (algebraMap _ V.K a)) := by
  obtain ⟨-, U, hy, n, f, J, h_cubic_bound_11, h_mul_le_12⟩ := hD x'
  obtain ⟨rfl, hdiff⟩ := algebra_map_injective_3 k V x' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat n _ h_cubic_bound_11
  simp only [Fin.cast_eq_self] at hdiff
  obtain ⟨b, hb⟩ := V.teichmuller_cover x'
  have hreg : ∀ i, ∃ a : V.X.presheaf.stalk x', algebraMap _ V.K a = V.coord i / V.coord b :=
    fun i => (V.mem_local_ring_iff_aeval b x').1 hb i
  choose a ha using hreg
  choose e he using fun i => hdiff (a i)
  choose O hO s hs using fun i j => V.X.presheaf.exists_germ_eq (e i j)
  refine ⟨U, f, J, U.1 ∩ (V.local_deriv_bound b).1 ∩ ⋂ i, ⋂ j, (O i j : Set V.X), ?_,
    ⟨⟨hy, hb⟩, Set.mem_iInter₂.2 hO⟩, fun z hz => hz.1.1, h_mul_le_12, ?_⟩
  · exact (U.1.isOpen.inter (V.local_deriv_bound b).1.isOpen).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => (O i j).isOpen)
  · intro x hxU hx a'
    have h_x_ne_zero : ∀ i j, x ∈ O i j := Set.mem_iInter₂.1 hx.2
    refine kaehler_differential_spanned_by_algebra_map hx.1.2 (fun i => ⟨fun j => V.X.presheaf.germ (O i j) x (h_x_ne_zero i j)
      (s i j), ?_⟩) a'
    rw [← ha i, he i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hs i j, germ_function_field_compat (hO i j) (h_x_ne_zero i j), germ_function_field_compat hy hxU]

theorem existence_of_generating_tuple_kahler_differential_scheme_theory (h_intro_13 : closed_point_density)
    (algebra_map_injective_3 : closed_point_kahler_spanning) {k : Type} [Field k] [NumberField k]
    (V : V_structure k) (D : V.X.IdealSheafData) (hD : is_regular_embedding D) :
    ∃ (t : ℕ) (u : Fin t → V.K), kaehler_span_condition D u := by
  choose U f J W h_is_open_w hxW hWU h_mul_le_12 hdiff using
    fun p : {x' : V.X // IsClosed ({x'} : Set V.X)} => local_differential_span_on_affine_open algebra_map_injective_3 V D hD p.1 p.2
  have hcomp : IsCompact (Set.univ : Set V.X) := by
    have : (Set.univ : Set V.X) = ⋃ b, ((V.local_deriv_bound b).1 : Set V.X) := by
      ext x
      simpa using V.teichmuller_cover x
    rw [this]
    exact isCompact_iUnion fun b => (V.local_deriv_bound b).2.isCompact
  have hcov : (Set.univ : Set V.X) ⊆ ⋃ p, W p := by
    intro x _
    obtain ⟨x', -, hxx', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := h_intro_13 k V x ⊤ (by simp)
    exact Set.mem_iUnion.2 ⟨⟨x', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩, hxx'.mem_open (h_is_open_w _) (hxW _)⟩
  obtain ⟨T, hT⟩ := hcomp.elim_finite_subcover W h_is_open_w hcov
  let F : T × Fin V.dim → V.K := fun q =>
    algebraMap _ V.K (V.X.presheaf.germ (U q.1.1).1 q.1.1.1 (hWU _ (hxW _)) (f q.1.1 q.2))
  refine ⟨Fintype.card (T × Fin V.dim), F ∘ (Fintype.equivFin _).symm, fun x => ?_⟩
  obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ x))
  refine ⟨fun i => V.X.presheaf.germ (U p).1 x (hWU p hxp) (f p i), J p, U p, hWU p hxp,
    ∏ i ∈ J p, f p i, hdiff p x (hWU p hxp) hxp, h_mul_le_12 p, ⟨1, by simp [map_prod]⟩,
    fun i _ => ⟨Fintype.equivFin _ (⟨p, hpT⟩, i), ?_⟩⟩
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact germ_function_field_compat (X := V.X) _ _ _

end bounded_height_framework.V.extended_scheme_height_properties
