import Statements.SerreUniformityQuestion
import Proofs.tower_divisibility

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem smooth_curve_field.definitions_eq_ref :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.elliptic_curve_torsion_height.number_field_height ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.elliptic_curve_torsion_height.base_tag_true ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.elliptic_curve_torsion_height.no_nontrivial_self_pairs ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.elliptic_curve_torsion_height.growth_param_conditions ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.elliptic_curve_torsion_height.normalization_structure :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem smooth_curve_field.T_r_determine_point (c : ℕ) (h : _root_.elliptic_curve_torsion_height.torsion_distribution_bound c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem smooth_curve_field.cut (c : ℕ) (h : _root_.elliptic_curve_torsion_height.torsion_distribution_bound c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem smooth_curve_field.main_gen_properties : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := smooth_curve_field.cut _ modular_forms_core.tower_divisibility_20
