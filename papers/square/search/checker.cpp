#include "core.hpp"
#include "six.hpp"
#include "seven.hpp"
#include "nine.hpp"

int main(int argc,char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    cert::Reader input;
    try {
        cert::require(argc==2,"usage: checker six|seven|nine < proof.bin");
        const std::string size=argv[1];
        if (size=="six") cert::six::run(input);
        else if (size=="seven") cert::seven::run(input);
        else if (size=="nine") cert::nine::run(input);
        else throw std::runtime_error("invalid problem");
        input.finish();
        std::cout << "PASS " << size << " " << input.offset << " bytes\n";
    } catch (const std::exception& err) {
        std::cerr << "Rejected at byte " << input.offset << ": " << err.what() << "\n";
        return 1;
    }
}
