import Proofs.spec_morphism_factorization
import Proofs.algebra_hom_topology

namespace galois_stabilizer_arithmetic.etale_algebra_analytic_topology

open CategoryTheory AlgebraicGeometry MonObj approximation_spec_factorization Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev over_spec_of : Over (Spec (.of F)) := Over.mk (to_subspace_family (algebraMap F R))

noncomputable def alg_ev_map (φ : R →ₐ[F] S) : over_spec_of F S ⟶ over_spec_of F R :=
  Over.homMk (to_subspace_family φ.toRingHom) ((spec_map_of_ring_hom_comp _ _).symm.trans (congrArg to_subspace_family φ.comp_algebraMap))

theorem over_hom_comp (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : alg_ev_map (ψ.comp φ) = alg_ev_map ψ ≫ alg_ev_map φ :=
  Over.OverMorphism.ext (spec_map_of_ring_hom_comp φ.toRingHom ψ.toRingHom)

noncomputable abbrev restrict_to_left_component (h : over_spec_of F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_lifted_homomorphism (θ : over_spec_of F R ⟶ X) {P : over_spec_of F S ⟶ X} {z : R →+* S} (h : restrict_to_left_component P = to_subspace_family z ≫ restrict_to_left_component θ) :
    ∃ w : R →ₐ[F] S, P = alg_ev_map w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : restrict_to_left_component θ ≫ X.hom = to_subspace_family (algebraMap F R) := Over.w θ
  have h1 : to_subspace_family (z.comp (algebraMap F R)) = to_subspace_family (algebraMap F S) := by
    rw [spec_map_of_ring_hom_comp, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (spec_map_injective_approximation_spec_factorization h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem open_immersion_factorization {Ω : Type} [Field Ω] [Algebra F Ω] (P : over_spec_of F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : over_spec_of F R ⟶ X) (_ : IsOpenImmersion (restrict_to_left_component θ))
      (w : R →ₐ[F] Ω), P = alg_ev_map w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := restrict_to_left_component P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := extension_exists (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := spec_map_factorization_local_ring (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_lifted_homomorphism (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem implies_loc (θ : over_spec_of F R ⟶ X) [IsOpenImmersion (restrict_to_left_component θ)] (h : over_spec_of F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : to_subspace_family z₀ ≫ restrict_to_left_component h = to_subspace_family w₀ ≫ restrict_to_left_component θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, alg_ev_map z ≫ h = alg_ev_map w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := basic_open_witness ((restrict_to_left_component θ).isOpenEmbedding.isOpen_range.preimage (restrict_to_left_component h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := adjoin_inverse_eval (restrict_to_left_component θ) (restrict_to_left_component h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [spec_map_cancel_right _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, reduction_coordinate_height_dichotomy, h7⟩ := exists_lifted_homomorphism θ (P := alg_ev_map z ≫ h) h4
    exact ⟨u, reduction_coordinate_height_dichotomy, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (over_spec_of F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : over_spec_of F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => alg_ev_map w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem over_complex_map_continuous (h : over_spec_of F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => alg_ev_map w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem over_complex_continuity_criterion {Z : Type} [TopologicalSpace Z] {c : (over_spec_of F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : over_spec_of F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (alg_ev_map w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem continuous_postcompose_morphism (φ : X ⟶ Y) : Continuous fun P : over_spec_of F ℂ ⟶ X => P ≫ φ :=
  over_complex_continuity_criterion fun _ _ _ h => by simpa only [Category.assoc] using over_complex_map_continuous (h ≫ φ)

theorem is_open_embedding_algebra_map (θ : over_spec_of F R ⟶ X) [IsOpenImmersion (restrict_to_left_component θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => alg_ev_map w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => alg_ev_map w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (spec_map_cancel_right (restrict_to_left_component θ) (congrArg restrict_to_left_component e))
  refine .of_continuous_injective_isOpenMap (over_complex_map_continuous θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := implies_loc θ h (congrArg restrict_to_left_component e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (evaluation_continuous_etale_algebra_analytic_topology f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((evaluation_continuous_etale_algebra_analytic_topology (g a)).tendsto z₀).div (((evaluation_continuous_etale_algebra_analytic_topology f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z reduction_coordinate_height_dichotomy h7
  exact ⟨W z, h7, (h2 z reduction_coordinate_height_dichotomy).symm⟩

theorem product_map_compatibility_etale_algebra_analytic_topology [MonObj X] (θ : over_spec_of F R ⟶ X) (κ : over_spec_of F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (alg_ev_map u ≫ θ) * (alg_ev_map w ≫ κ) =
      alg_ev_map (productMap u w) ≫ ((alg_ev_map includeLeft ≫ θ) * (alg_ev_map includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← over_hom_comp, ← over_hom_comp,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem continuous_product_map : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  pair_shift.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((evaluation_continuous_etale_algebra_analytic_topology a).comp continuous_fst).mul ((evaluation_continuous_etale_algebra_analytic_topology b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (over_spec_of F ℂ ⟶ X) where
  continuous_inv := continuous_postcompose_morphism _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := open_immersion_factorization P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := open_immersion_factorization Q
    refine (((is_open_embedding_algebra_map θ).prodMap (is_open_embedding_algebra_map κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((over_complex_map_continuous _).comp continuous_product_map).congr fun x => (product_map_compatibility_etale_algebra_analytic_topology θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def germ_coe_ring_hom_etale_algebra_analytic_topology : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def mollified_bound : ValuationSubring E where
  carrier := {x | ∃ a C, x = germ_coe_ring_hom_etale_algebra_analytic_topology 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, germ_coe_ring_hom_etale_algebra_analytic_topology 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem pi_adic_approximation (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 ho⟩

end

theorem proper_adic_points_compact [IsProper X.hom] : CompactSpace (over_spec_of F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := proper_morphism_finite_affine_cover X.hom
  let θ : ∀ j, over_spec_of F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (restrict_to_left_component (θ j)) := fun j => (C j).derivative_injectivity
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = alg_ev_map w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (restrict_to_left_component P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := spec_map_factorization_local_ring _ _ hj
      exact ⟨j, (exists_lifted_homomorphism (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : over_spec_of F ℂ ⟶ X) (h : ∃ w, P = alg_ev_map w ≫ θ j) => h
  let z := (germ_coe_ring_hom_etale_algebra_analytic_topology 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = germ_coe_ring_hom_etale_algebra_analytic_topology 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := gen_sub_iterate X.hom (mollified_bound 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (to_subspace_family z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← spec_map_of_ring_hom_comp]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (mollified_bound 𝒰)))
  obtain ⟨u, rfl⟩ := spec_map_factorization_local_ring _ _ hk
  rw [← Category.assoc, ← spec_map_of_ring_hom_comp] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := implies_loc (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := pi_adic_approximation 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : germ_coe_ring_hom_etale_algebra_analytic_topology 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 two_pow_le_ack_three
    rwa [v2 _ p1, ← two_pow_le_ack_three, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((over_complex_map_continuous (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end galois_stabilizer_arithmetic.etale_algebra_analytic_topology
