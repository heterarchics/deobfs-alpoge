module
public import Proofs.geometric_height_statements
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open AlgebraicGeometry CategoryTheory bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace ideal_sheaf_finite_support_statement
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} (Y : V.X.IdealSheafData)

theorem ideal_germ_in_mapped_ideal {U U' : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1) (h_x_in_u : x ∈ U'.1)
    {a : Γ(V.X, U'.1)} (ha : a ∈ Y.ideal U') :
    V.X.presheaf.germ U'.1 x h_x_in_u a ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom := by
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 U'.2 x ⟨hxU, h_x_in_u⟩
  have hWU : V.X.affineBasicOpen f ≤ U := V.X.basicOpen_le f
  have h_affine_basic_open_le : V.X.affineBasicOpen f ≤ U' := by
    show V.X.basicOpen f ≤ U'.1
    rw [hfg]
    exact V.X.basicOpen_le g
  have h₁ := Y.ideal_le_comap_ideal h_affine_basic_open_le ha
  rw [Ideal.mem_comap, ← Y.map_ideal hWU] at h₁
  have h₂ := Ideal.mem_map_of_mem (V.X.presheaf.germ (V.X.affineBasicOpen f).1 x hxf).hom h₁
  rw [Ideal.map_map] at h₂
  convert h₂ using 2
  · exact RingHom.ext fun s ↦
      (V.X.presheaf.germ_res_apply (homOfLE (show (V.X.affineBasicOpen f).1 ≤ U.1 from hWU)) x hxf s).symm
  · exact (V.X.presheaf.germ_res_apply (homOfLE (show (V.X.affineBasicOpen f).1 ≤ U'.1 from h_affine_basic_open_le)) x hxf a).symm


theorem stalk_ideal_represented_by_section {U : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1)
    {z : V.X.presheaf.stalk x} (hz : z ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom) :
    ∃ (W : V.X.affineOpens) (hxW : x ∈ W.1), ∃ a ∈ Y.ideal W, V.X.presheaf.germ W.1 x hxW a = z := by
  let _ : Algebra Γ(V.X, U.1) (V.X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk V.X.presheaf ⟨x, hxU⟩
  have := U.2.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨⟨⟨a, ha⟩, ⟨s, hs⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (V.X.presheaf.stalk x)).mp hz
  have transcendence_basis_implies_intermediate_field_generation : IsUnit (V.X.presheaf.germ U.1 x hxU s) :=
    IsLocalization.map_units (V.X.presheaf.stalk x) (⟨s, hs⟩ : (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl)
  have hxs : x ∈ (V.X.affineBasicOpen s).1 := (V.X.mem_basicOpen s x hxU).mpr transcendence_basis_implies_intermediate_field_generation
  have hWU : (V.X.affineBasicOpen s).1 ≤ U.1 := V.X.basicOpen_le s
  have h_log_sum_bound_2 : IsUnit (V.X.presheaf.map (homOfLE hWU).op s) := V.X.toRingedSpace.isUnit_res_basicOpen s
  obtain ⟨u, hu⟩ : ∃ u : Γ(V.X, (V.X.affineBasicOpen s).1),
      u * V.X.presheaf.map (homOfLE hWU).op s = 1 := h_log_sum_bound_2.exists_left_inv
  refine ⟨V.X.affineBasicOpen s, hxs, u * V.X.presheaf.map (homOfLE hWU).op a,
    Ideal.mul_mem_left _ _ (Y.ideal_le_comap_ideal (U := V.X.affineBasicOpen s) hWU ha), ?_⟩
  have hres : ∀ b : Γ(V.X, U.1), V.X.presheaf.germ (V.X.affineBasicOpen s).1 x hxs
      (V.X.presheaf.map (homOfLE hWU).op b) = V.X.presheaf.germ U.1 x hxU b := fun b ↦
    V.X.presheaf.germ_res_apply (homOfLE hWU) x hxs b
  have h₁ : V.X.presheaf.germ (V.X.affineBasicOpen s).1 x hxs u * V.X.presheaf.germ U.1 x hxU s = 1 := by
    rw [← hres, ← map_mul]
    exact (congrArg _ hu).trans (map_one _)
  have e' : z * V.X.presheaf.germ U.1 x hxU s = V.X.presheaf.germ U.1 x hxU a := e
  rw [map_mul, hres, ← e', mul_left_comm, h₁, mul_one]

theorem membership_iff_stalk_ideal_image {U : V.X.affineOpens} {x : V.X} (hxU : x ∈ U.1) {f : V.K} :
    f ∈ stalk_ideal_membership Y x ↔ ∃ z ∈ (Y.ideal U).map (V.X.presheaf.germ U.1 x hxU).hom,
      algebraMap (V.X.presheaf.stalk x) V.K z = f := by
  constructor
  · rintro ⟨U', h_x_in_u, a, ha, rfl⟩
    exact ⟨_, ideal_germ_in_mapped_ideal Y hxU h_x_in_u ha, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨W, hxW, a, ha, rfl⟩ := stalk_ideal_represented_by_section Y hxU hz
    exact ⟨W, hxW, a, ha, rfl⟩

theorem germ_function_field_spanning_ideal {U : V.X.affineOpens} [Nonempty U.1] {n : ℕ} {a : Fin n → Γ(V.X, U.1)}
    (ha : Ideal.span (Set.range a) = Y.ideal U) :
    generates_ideal_on_affine_open Y U fun i ↦ V.X.germToFunctionField U.1 (a i) := by
  intro x hxU f
  rw [membership_iff_stalk_ideal_image Y hxU, ← ha, Ideal.map_span, ← Set.range_comp]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    refine ⟨fun i ↦ algebraMap _ V.K (c i), fun i ↦ ⟨c i, rfl⟩, ?_⟩
    simp [map_sum, Scheme.algebraMap_germ_eq_germToFunctionField (hx := hxU)]
  · rintro ⟨c, hc, rfl⟩
    choose s hs using hc
    refine ⟨∑ i, s i * V.X.presheaf.germ U.1 x hxU (a i),
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨s, rfl⟩, ?_⟩
    simp [map_sum, hs, Scheme.algebraMap_germ_eq_germToFunctionField (hx := hxU)]

theorem ideal_is_finitely_generated (U : V.X.affineOpens) : (Y.ideal U).FG := by
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.toBase
  have : IsNoetherianRing Γ(V.X, U.1) := IsLocallyNoetherian.component_noetherian U
  exact IsNoetherian.noetherian _

def extend_fin_vector {n : ℕ} (g : Fin n → V.K) (i : ℕ) : V.K := if hi : i < n then g ⟨i, hi⟩ else 0

theorem monotone_in_length {U : V.X.affineOpens} {n : ℕ} {g : Fin n → V.K}
    (hg : generates_ideal_on_affine_open Y U g) {m : ℕ} (hm : n ≤ m) :
    generates_ideal_on_affine_open Y U fun i : Fin m ↦ extend_fin_vector g i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro x hxU f
  rw [hg x hxU f]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨Fin.append c 0, fun i ↦ Fin.addCases (by simpa using hc) (fun _ ↦ ⟨0, by simp⟩) i, ?_⟩
    simp [Fin.sum_univ_add, extend_fin_vector]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ c (Fin.castAdd d i), fun i ↦ hc _, ?_⟩
    simp [Fin.sum_univ_add, extend_fin_vector]

end ideal_sheaf_finite_support_statement

open ideal_sheaf_finite_support_statement in
theorem main_theorem_geometric_height_bound_statements : ideal_sheaf_finite_support_statement := by
  intro k _ V Y
  refine ⟨fun hY hs ↦ hY (Scheme.IdealSheafData.support_eq_top_iff.mp hs), fun U ↦ ?_⟩
  by_cases hU : Nonempty U.1
  · obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (ideal_is_finitely_generated Y U)
    refine ⟨n, extend_fin_vector fun i ↦ V.X.germToFunctionField U.1 (a i), fun i hi ↦ ?_, fun m hm ↦
      monotone_in_length Y (germ_function_field_spanning_ideal Y ha) hm⟩
    simp [extend_fin_vector, Nat.not_lt.mpr hi]
  · exact ⟨0, fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ x hx ↦ (hU ⟨⟨x, hx⟩⟩).elim⟩
end bounded_height_framework.distance_completeness.geometric_height_bound_statements
