import Proofs.homogeneous_ideal_properties
import Proofs.valuation_ring_homogeneous_ideals

set_option autoImplicit false
noncomputable section
open MvPolynomial IsLocalRing

namespace ideal_saturation_main_theorems.W

theorem polynomial_growth_bound.eval_map_iff_aeval {N c : ℕ} {A k J : Type} [CommRing A] [CommRing k] (φ : A →+* k) (x : Fin N → k) (G : J → exponential_map_posdef N A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (det_update_col_def G ι κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G (ι i)))).det := (eval₂Hom φ x).map_det _

theorem discrete_valuation_span_conclusion : auxiliary_data_spectral_sl2_analytic → derivation_frame_existence.primcodable_structure.closure_under_arithmetic → entropy_admissibility → alg_closed_nonvanishing_property → discrete_valuation_span_property := by
  rintro o - lw ⟨c, cc, h⟩
  refine ⟨c, cc, fun σ => ⟨(h σ).1, fun N n d a b K _ _ O I s m sum_is_type_fn q G _ hG => ?_⟩⟩
  have key : ∀ (k : Type) [Field k] (φ : O →+* k) x, is_pull_family (gen G) φ x → is_pull_family (I.comap (map O.subtype)) φ x ∧
      ∃ (ι : Fin (N - (n + 1)) → Fin q) (κ : Fin (N - (n + 1)) → Fin N), eval₂ φ x (det_update_col_def G ι κ) ≠ 0 := by
    intro k _ φ x hx
    obtain ⟨L, _, supported_by_K_only, _, O', f, y, hf, hy⟩ := polynomial_growth_bound.var_selector O φ x
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    have h_proj_onto_lie : saturation_2 I = I := by
      have e : I = saturation_2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext m.cut
      exact ((congrArg saturation_2 e).trans (o.sat N K _).2.1).trans e.symm
    have m' : entropy_axioms_full n d a b (I.map (map (algebraMap K L))) := by
      have := ((o.sat N K I).2.2.2.2.2.2 L (algebraMap K L)).2.2.2.2 n d a b m
      rwa [(o.field N K L I).2.1, h_proj_onto_lie] at this
    have cl := (o.closure N K L O O' f I hf).2
    have r := (h σ).2 N n d a b L O' _ s m' (by rw [cl]; exact ((lw N n O _).2 sum_is_type_fn).2.1 O' f) supported_by_K_only y
    rw [cl] at r
    have ev : ∀ g, eval₂ (residue O') y (map f g) = 0 ↔ eval₂ φ x g = 0 := fun g => by rw [eval₂_map]; exact hy g
    have G_composition : ∀ g ∈ (I.comap (map O.subtype)).map (map f), g.IsHomogeneous (c σ) → ∃ u : Fin q → O', ∑ j, u j • map f (G j) = g := fun g hg d' =>
      polynomial_growth_bound.triple_from_pair f (fun p hp => (hG _).2 ⟨by
        rw [Ideal.mem_comap, ← polynomial_growth_bound.graded_map_preserves_homogeneous_components]
        exact ((lw N n K I).1 d a b m).2.1 _ hp _, homogeneousComponent_isHomogeneous ..⟩) hg d'
    have residual_vector : y ≠ 0 := fun e => hx.1 (funext fun i => by
      have := hy (X i)
      rw [eval₂_X, eval₂_X, e] at this
      exact this.1 rfl)
    obtain ⟨on, G', κ, hG', extended_model⟩ := r residual_vector fun g hg d' => by
      obtain ⟨u, rfl⟩ := G_composition g hg d'
      rw [eval₂_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [smul_eq_C_mul, eval₂_mul, (ev _).2 (hx.2 _ (Ideal.subset_span ⟨j, rfl⟩)), mul_zero]
    refine ⟨⟨hx.1, fun g hg => (ev g).1 (on.2 _ (Ideal.mem_map_of_mem _ hg))⟩, ?_⟩
    choose u hu using fun j => G_composition _ (hG' j).1 (hG' j).2
    obtain ⟨ι, hι⟩ := polynomial_growth_bound.row_at_label (fun i l => residue O' (u i l)) (fun l j => eval₂ ((residue O').comp f) y (pderiv (κ j) (G l))) fun e => extended_model (by
      refine (polynomial_growth_bound.eval_map_iff_aeval (residue O') y G' id κ).trans (Eq.trans (congrArg Matrix.det (Matrix.ext fun i j => ?_)) e)
      rw [Matrix.of_apply, Matrix.of_apply, id, ← hu i]
      exact polynomial_growth_bound.indicator_map f (residue O') y (u i) G (κ j))
    exact ⟨ι, κ, fun e => hι ((polynomial_growth_bound.eval_map_iff_aeval ((residue O').comp f) y G ι κ).symm.trans ((hy (det_update_col_def G ι κ)).2 e))⟩
  exact ⟨fun k _ φ x hx => (key k φ x hx).2, fun k _ φ x hx => (key k φ x hx).1⟩

end ideal_saturation_main_theorems.W
