"""Part VII: when two runs bound every material, and one run that does where they fail.

structure        points, redistribution matrix, coupling, and the test for two runs
materials        creep curves, the band between them, and materials inside it
runs             creep histories, the two runs, and the search for the worst allowed material
one_run          the bound from one run, for any model given by its integration points
yielding         metal that yields and hardens
service          service in dwells
solid, regions   solids meshed with tetrahedra, and the regions whose mean damage is asked for
calculix         the bound for a model in an input file of CalculiX
carburised       a wall of Type 316H steel with a carburised layer
held_bar, tubes  a bar held at a fixed length, and a tube under pressure
tube_tests, carburised_bars   published tests

Units: stress in units of a reference stress, strain in units of that stress over Young's modulus,
time in units of the time in which creep at the reference stress reaches that strain.
"""
